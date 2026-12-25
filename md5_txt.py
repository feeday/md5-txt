# -*- coding: utf-8 -*-
"""
多目录批量提取文件路径及 MD5（SQLite 断点续跑版）

功能：
1. 一次添加多个目录，按目录逐个扫描；每个目录单独生成 TXT 和 SQLite 断点库。
2. TXT 格式保持兼容：绝对路径|MD5
3. SQLite 保存文件大小、修改时间、MD5 和处理状态；再次运行自动复用未变化文件。
4. 使用 os.scandir 递归枚举，避免把全部文件路径装入内存。
5. 支持 1/2/4/8 线程；默认 1 线程，适合机械硬盘和 NAS。
6. 支持 1/4/8 MB 分块读取；默认 1 MB。
7. 显示扫描进度、MD5 进度、文件数和容量进度。
8. 只把成功结果作为断点缓存；失败/变化文件下次运行自动重试。
9. TXT 先写临时文件，完成后替换，避免中断破坏上一份完整结果。
10. 默认跳过 .db 文件；可选扫描或二次确认后删除。

输出位置（每个所选目录分别生成）：
    <所选目录的上级目录>/<目录名>.txt
    <所选目录的上级目录>/<目录名>.md5.sqlite3

使用：
    双击运行；点击“添加目录”可连续添加多个目录，再点击“开始批量扫描”。

注意：
- 多个目录按顺序处理，避免同时扫描多个机械盘/NAS目录造成磁盘争用。
- 如果选择了父目录和它的子目录，两者会分别生成报告，因此重叠部分会重复扫描。
- 扫描期间请勿移动/重命名正在处理的文件。
"""

import os
import sys
import time
import uuid
import queue
import sqlite3
import hashlib
import stat
import threading
import traceback
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed

import tkinter as tk
from tkinter import ttk, filedialog, messagebox


# =========================
# 默认参数
# =========================
DEFAULT_CHUNK_SIZE = 1024 * 1024       # 1 MB
DB_BATCH_SIZE = 1500                   # SQLite 批量写入条数
HASH_BATCH_SIZE = 96                   # 每批提交给工作线程的文件数
SCAN_LOG_INTERVAL = 1.0                # 扫描阶段状态刷新间隔（秒）
PROGRESS_INTERVAL = 0.4                # MD5 进度刷新间隔（秒）
SQLITE_TIMEOUT = 60


def norm_path(path):
    """生成用于比较路径的规范化绝对路径。"""
    return os.path.normcase(os.path.abspath(os.path.normpath(path)))


def safe_error_text(value):
    """避免错误信息破坏 TXT 单行格式。"""
    return str(value).replace("\r", " ").replace("\n", " ").replace("|", "/")


def emit_log(emit, message):
    emit(("log", str(message)))


def make_artifact_exclusions(roots):
    """
    收集本批次所有输出文件路径。
    这样即使某个目录是另一个所选目录的子目录，也不会把 TXT/SQLite/WAL 文件再次纳入 MD5。
    """
    excluded = set()
    for root in roots:
        p = Path(root)
        base = p.parent
        name = p.name
        names = (
            f"{name}.txt",
            f"{name}.txt.tmp",
            f"{name}.md5.sqlite3",
            f"{name}.md5.sqlite3-wal",
            f"{name}.md5.sqlite3-shm",
        )
        for item in names:
            excluded.add(norm_path(str(base / item)))
    return excluded


def db_connect(db_path):
    conn = sqlite3.connect(str(db_path), timeout=SQLITE_TIMEOUT)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA temp_store=FILE")
    conn.execute("PRAGMA cache_size=-32768")  # SQLite 页缓存约 32 MB
    conn.execute("""
        CREATE TABLE IF NOT EXISTS files (
            path TEXT PRIMARY KEY,
            size INTEGER NOT NULL,
            mtime_ns INTEGER NOT NULL,
            md5 TEXT,
            status TEXT NOT NULL DEFAULT 'pending',
            error TEXT,
            scan_id TEXT NOT NULL
        )
    """)
    conn.execute("CREATE INDEX IF NOT EXISTS idx_files_status_path ON files(status, path)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_files_scan_id ON files(scan_id)")
    conn.commit()
    return conn


def add_scan_batch(conn, rows):
    """
    rows: [(path, size, mtime_ns, scan_id), ...]
    仅当路径、大小、修改时间均未变化且旧状态为 done 时，复用原 MD5。
    其他情况重置为 pending。
    """
    conn.executemany("""
        INSERT INTO files(path, size, mtime_ns, md5, status, error, scan_id)
        VALUES (?, ?, ?, NULL, 'pending', NULL, ?)
        ON CONFLICT(path) DO UPDATE SET
            size = excluded.size,
            mtime_ns = excluded.mtime_ns,
            md5 = CASE
                WHEN files.size = excluded.size
                 AND files.mtime_ns = excluded.mtime_ns
                 AND files.status = 'done'
                THEN files.md5
                ELSE NULL
            END,
            status = CASE
                WHEN files.size = excluded.size
                 AND files.mtime_ns = excluded.mtime_ns
                 AND files.status = 'done'
                THEN 'done'
                ELSE 'pending'
            END,
            error = NULL,
            scan_id = excluded.scan_id
    """, rows)


def scan_into_sqlite(root_dir, conn, scan_id, excluded_paths, db_policy,
                     stop_event, emit):
    """
    使用 os.scandir 递归扫描，并分批写入 SQLite。
    不把全量文件清单保存在 Python 内存中。
    """
    stack = [root_dir]
    batch = []
    scanned = 0
    scan_errors = 0
    skipped_db = 0
    deleted_db = 0
    delete_failed = 0
    skipped_reparse_dirs = 0
    last_log = time.monotonic()

    while stack:
        if stop_event.is_set():
            break

        current_dir = stack.pop()
        try:
            with os.scandir(current_dir) as iterator:
                for entry in iterator:
                    if stop_event.is_set():
                        break

                    try:
                        entry_path = entry.path
                        normalized = norm_path(entry_path)

                        if normalized in excluded_paths:
                            continue

                        # 不跟随符号链接，避免目录循环或越界扫描。
                        if entry.is_dir(follow_symlinks=False):
                            try:
                                st_dir = entry.stat(follow_symlinks=False)
                                attrs = getattr(st_dir, "st_file_attributes", 0)
                                is_reparse = bool(attrs & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400))
                                if is_reparse:
                                    skipped_reparse_dirs += 1
                                    continue
                            except OSError:
                                scan_errors += 1
                                continue
                            stack.append(entry_path)
                            continue

                        if not entry.is_file(follow_symlinks=False):
                            continue

                        # 跳过/删除 .db 策略
                        if entry.name.lower().endswith(".db"):
                            if db_policy == "skip":
                                skipped_db += 1
                                continue
                            if db_policy == "delete":
                                try:
                                    os.remove(entry_path)
                                    deleted_db += 1
                                    continue
                                except OSError:
                                    delete_failed += 1
                                    # 删除失败则继续纳入 MD5，避免遗漏仍存在的文件。

                        st = entry.stat(follow_symlinks=False)
                        size = int(st.st_size)
                        mtime_ns = int(getattr(st, "st_mtime_ns", int(st.st_mtime * 1_000_000_000)))
                        batch.append((entry_path, size, mtime_ns, scan_id))
                        scanned += 1

                        if len(batch) >= DB_BATCH_SIZE:
                            add_scan_batch(conn, batch)
                            conn.commit()
                            batch.clear()

                        now = time.monotonic()
                        if now - last_log >= SCAN_LOG_INTERVAL:
                            emit(("scan", scanned, 0,
                                  f"正在枚举：已发现 {scanned:,} 个文件"))
                            last_log = now

                    except OSError:
                        scan_errors += 1

        except OSError as exc:
            scan_errors += 1
            emit_log(emit, f"目录访问失败：{current_dir} | {exc}")

    if batch:
        add_scan_batch(conn, batch)
        conn.commit()

    stopped = stop_event.is_set()

    # 只有完整且无目录/文件枚举错误时，才清理上次已不存在的路径。
    # 如果有权限错误，保留旧记录，避免把暂时不可访问目录中的历史记录误删。
    if not stopped and scan_errors == 0:
        conn.execute("DELETE FROM files WHERE scan_id <> ?", (scan_id,))
        conn.commit()
    elif scan_errors:
        emit_log(emit, "提示：本次枚举存在访问错误，未清理断点库中的旧路径记录，以免误删不可访问目录的记录。")

    return {
        "scanned": scanned,
        "scan_errors": scan_errors,
        "skipped_db": skipped_db,
        "deleted_db": deleted_db,
        "delete_failed": delete_failed,
        "skipped_reparse_dirs": skipped_reparse_dirs,
        "stopped": stopped,
    }


def hash_one_file(path, expected_size, expected_mtime_ns, chunk_size):
    """
    计算单个文件 MD5。
    读取前后检查文件状态；若文件在扫描/读取期间发生变化，不缓存结果。
    """
    try:
        before = os.stat(path)
        before_mtime = int(getattr(before, "st_mtime_ns", int(before.st_mtime * 1_000_000_000)))

        if int(before.st_size) != expected_size or before_mtime != expected_mtime_ns:
            return path, "changed", None, "文件在枚举后发生变化"

        try:
            md5_obj = hashlib.md5(usedforsecurity=False)
        except TypeError:
            md5_obj = hashlib.md5()

        bytes_read = 0
        with open(path, "rb", buffering=0) as f:
            while True:
                block = f.read(chunk_size)
                if not block:
                    break
                md5_obj.update(block)
                bytes_read += len(block)

        after = os.stat(path)
        after_mtime = int(getattr(after, "st_mtime_ns", int(after.st_mtime * 1_000_000_000)))

        if (
            bytes_read != expected_size
            or int(after.st_size) != expected_size
            or after_mtime != expected_mtime_ns
            or int(after.st_size) != int(before.st_size)
            or after_mtime != before_mtime
        ):
            return path, "changed", None, "文件在 MD5 计算期间发生变化"

        return path, "done", md5_obj.hexdigest(), None

    except Exception as exc:
        return path, "error", None, safe_error_text(exc)


def get_db_totals(conn):
    row = conn.execute("""
        SELECT
            COUNT(*),
            COALESCE(SUM(size), 0),
            SUM(CASE WHEN status = 'done' THEN 1 ELSE 0 END),
            COALESCE(SUM(CASE WHEN status = 'done' THEN size ELSE 0 END), 0)
        FROM files
    """).fetchone()
    total_count, total_bytes, done_count, done_bytes = row
    return int(total_count or 0), int(total_bytes or 0), int(done_count or 0), int(done_bytes or 0)


def hash_pending_files(conn, chunk_size, workers, stop_event, emit):
    """分批读取待处理路径；工作线程只负责读文件，SQLite 仅由主线程写入。"""
    # 上次失败或变化的文件本次重新尝试一次。
    conn.execute("UPDATE files SET status='pending' WHERE status <> 'done'")
    conn.commit()

    total_count, total_bytes, done_count, done_bytes = get_db_totals(conn)
    processed_count = done_count
    processed_bytes = done_bytes
    last_progress = 0.0

    emit(("progress", processed_count, total_count,
          f"MD5：{processed_count:,}/{total_count:,} 个文件"))

    with ThreadPoolExecutor(max_workers=workers) as pool:
        while not stop_event.is_set():
            rows = conn.execute("""
                SELECT path, size, mtime_ns
                FROM files
                WHERE status = 'pending'
                ORDER BY path
                LIMIT ?
            """, (HASH_BATCH_SIZE,)).fetchall()

            if not rows:
                break

            futures = [
                pool.submit(hash_one_file, path, int(size), int(mtime_ns), chunk_size)
                for path, size, mtime_ns in rows
            ]

            updates = []
            for future in as_completed(futures):
                path, status, md5_value, error = future.result()
                updates.append((md5_value, status, error, path))

            conn.executemany("""
                UPDATE files
                SET md5 = ?, status = ?, error = ?
                WHERE path = ?
            """, updates)
            conn.commit()

            processed_count += len(updates)
            processed_bytes += sum(int(row[1]) for row in rows)

            now = time.monotonic()
            if now - last_progress >= PROGRESS_INTERVAL:
                percent = (processed_count / total_count * 100.0) if total_count else 100.0
                gb_done = processed_bytes / (1024 ** 3)
                gb_total = total_bytes / (1024 ** 3)
                emit(("progress", processed_count, total_count,
                      f"MD5：{processed_count:,}/{total_count:,} 个文件 "
                      f"({percent:.1f}%) | 容量 {gb_done:.2f}/{gb_total:.2f} GB"))
                last_progress = now

    stopped = stop_event.is_set()
    return {
        "total_count": total_count,
        "total_bytes": total_bytes,
        "processed_count": processed_count,
        "processed_bytes": processed_bytes,
        "stopped": stopped,
    }


def export_txt_atomic(conn, output_txt, emit):
    """按路径排序流式导出；完成后再替换正式 TXT。"""
    temp_path = str(output_txt) + ".tmp"
    row_count = 0

    try:
        with open(temp_path, "w", encoding="utf-8", buffering=1024 * 1024, newline="\n") as fout:
            cursor = conn.execute("""
                SELECT path, md5, status, error
                FROM files
                ORDER BY path
            """)
            for path, md5_value, status, error in cursor:
                if status == "done" and md5_value:
                    value = md5_value
                else:
                    detail = safe_error_text(error or status or "未完成")
                    value = f"ERROR[{status}]: {detail}"
                fout.write(f"{path}|{value}\n")
                row_count += 1

            fout.flush()
            os.fsync(fout.fileno())

        os.replace(temp_path, output_txt)
        return row_count

    except Exception:
        emit_log(emit, f"TXT 导出失败，临时文件保留：{temp_path}")
        raise


def process_one_root(root_dir, all_excluded, chunk_size, workers,
                     db_policy, stop_event, emit):
    root_dir = os.path.abspath(os.path.normpath(root_dir))
    root_path = Path(root_dir)

    root_name = root_path.name or root_path.anchor.replace("\\", "").replace("/", "").replace(":", "") or "root"
    output_txt = root_path.parent / f"{root_name}.txt"
    db_path = root_path.parent / f"{root_name}.md5.sqlite3"

    emit_log(emit, "")
    emit_log(emit, "=" * 68)
    emit_log(emit, f"开始目录：{root_dir}")
    emit_log(emit, f"TXT 输出：{output_txt}")
    emit_log(emit, f"断点库：{db_path}")
    emit_log(emit, "=" * 68)

    conn = db_connect(db_path)
    try:
        scan_id = uuid.uuid4().hex
        emit_log(emit, "阶段 1/3：递归枚举文件并写入 SQLite……")
        scan_result = scan_into_sqlite(
            root_dir, conn, scan_id, all_excluded, db_policy, stop_event, emit
        )

        if scan_result["stopped"]:
            emit_log(emit, "收到停止请求：已保存当前扫描断点，保留上一份完整 TXT。")
            return {"root": root_dir, "stopped": True}

        emit_log(
            emit,
            f"枚举完成：本次发现 {scan_result['scanned']:,} 个文件；"
            f"访问错误 {scan_result['scan_errors']:,}；"
            f"跳过 DB {scan_result['skipped_db']:,}；"
            f"删除 DB {scan_result['deleted_db']:,}；"
            f"删除失败 {scan_result['delete_failed']:,}；"
            f"跳过链接目录 {scan_result['skipped_reparse_dirs']:,}"
        )

        total_count, total_bytes, done_count, done_bytes = get_db_totals(conn)
        pending_count = total_count - done_count
        emit_log(
            emit,
            f"当前断点：总文件 {total_count:,}，已完成 {done_count:,}，"
            f"待计算/需重试 {pending_count:,}，总容量 {total_bytes / (1024 ** 3):.2f} GB"
        )

        emit_log(emit, "阶段 2/3：计算 MD5（已完成且大小/修改时间未变的文件自动跳过）……")
        hash_result = hash_pending_files(
            conn, chunk_size, workers, stop_event, emit
        )

        if hash_result["stopped"]:
            emit_log(emit, "收到停止请求：本批 MD5 结果已写入 SQLite，保留上一份完整 TXT。")
            return {"root": root_dir, "stopped": True}

        emit_log(emit, "阶段 3/3：生成 TXT……")
        row_count = export_txt_atomic(conn, output_txt, emit)

        total_count, total_bytes, done_count, done_bytes = get_db_totals(conn)
        error_count = total_count - done_count

        emit_log(emit, "-" * 68)
        emit_log(emit, f"完成目录：{root_dir}")
        emit_log(emit, f"文件记录：{total_count:,}")
        emit_log(emit, f"MD5 成功：{done_count:,}")
        emit_log(emit, f"失败/变化：{error_count:,}")
        emit_log(emit, f"TXT 行数：{row_count:,}")
        emit_log(emit, f"数据容量：{total_bytes / (1024 ** 3):.2f} GB")
        emit_log(emit, f"TXT：{output_txt}")
        emit_log(emit, f"SQLite：{db_path}")
        emit_log(emit, "-" * 68)

        return {
            "root": root_dir,
            "stopped": False,
            "total": total_count,
            "success": done_count,
            "errors": error_count,
            "output": str(output_txt),
        }

    finally:
        try:
            conn.commit()
            conn.execute("PRAGMA wal_checkpoint(PASSIVE)")
        except Exception:
            pass
        conn.close()


# =========================
# Tkinter 多目录操作界面
# =========================
class MD5BatchApp:
    def __init__(self, root):
        self.root = root
        self.root.title("多目录批量提取文件路径及 MD5")
        self.root.geometry("980x720")
        self.root.minsize(820, 600)

        self.roots = []
        self.msg_queue = queue.Queue()
        self.stop_event = threading.Event()
        self.worker_thread = None
        self.running = False

        self.chunk_var = tk.StringVar(value="1 MB")
        self.workers_var = tk.StringVar(value="1")
        self.db_policy_var = tk.StringVar(value="跳过 .db（推荐）")
        self.status_var = tk.StringVar(value="请添加一个或多个目录。")

        self._build_ui()
        self.root.after(150, self._poll_queue)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _build_ui(self):
        main = ttk.Frame(self.root, padding=12)
        main.pack(fill="both", expand=True)

        ttk.Label(
            main,
            text="多目录批量扫描：每个目录单独生成 TXT 和 SQLite 断点库",
            font=("Microsoft YaHei UI", 12, "bold")
        ).pack(anchor="w", pady=(0, 8))

        ttk.Label(
            main,
            text="点击“添加目录”可连续选择多个目录。程序按顺序扫描，避免多个目录同时读取造成磁盘争用。",
            foreground="#555555"
        ).pack(anchor="w", pady=(0, 8))

        list_frame = ttk.LabelFrame(main, text="待扫描目录", padding=8)
        list_frame.pack(fill="both", expand=False)

        list_inner = ttk.Frame(list_frame)
        list_inner.pack(fill="both", expand=True)

        self.listbox = tk.Listbox(
            list_inner, height=8, selectmode=tk.EXTENDED,
            font=("Consolas", 9), activestyle="dotbox"
        )
        self.listbox.pack(side="left", fill="both", expand=True)

        scrollbar = ttk.Scrollbar(list_inner, orient="vertical", command=self.listbox.yview)
        scrollbar.pack(side="right", fill="y")
        self.listbox.configure(yscrollcommand=scrollbar.set)

        btn_frame = ttk.Frame(list_frame)
        btn_frame.pack(fill="x", pady=(8, 0))
        self.add_btn = ttk.Button(btn_frame, text="添加目录", command=self.add_directory)
        self.add_btn.pack(side="left")
        self.remove_btn = ttk.Button(btn_frame, text="移除选中", command=self.remove_selected)
        self.remove_btn.pack(side="left", padx=6)
        self.clear_btn = ttk.Button(btn_frame, text="清空列表", command=self.clear_directories)
        self.clear_btn.pack(side="left")

        options = ttk.LabelFrame(main, text="扫描设置", padding=8)
        options.pack(fill="x", pady=(10, 0))

        row1 = ttk.Frame(options)
        row1.pack(fill="x", pady=3)

        ttk.Label(row1, text="MD5 分块大小：").pack(side="left")
        self.chunk_combo = ttk.Combobox(
            row1, textvariable=self.chunk_var,
            values=("256 KB", "1 MB", "4 MB", "8 MB"),
            state="readonly", width=10
        )
        self.chunk_combo.pack(side="left", padx=(0, 18))

        ttk.Label(row1, text="并发线程：").pack(side="left")
        self.worker_combo = ttk.Combobox(
            row1, textvariable=self.workers_var,
            values=("1", "2", "4", "8"),
            state="readonly", width=6
        )
        self.worker_combo.pack(side="left", padx=(0, 18))

        ttk.Label(row1, text="DB 文件处理：").pack(side="left")
        self.db_combo = ttk.Combobox(
            row1, textvariable=self.db_policy_var,
            values=("跳过 .db（推荐）", "扫描 .db", "删除 .db（危险）"),
            state="readonly", width=20
        )
        self.db_combo.pack(side="left")

        ttk.Label(
            options,
            text="建议：机械硬盘/NAS 默认 1 线程；SSD 可测试 2～4 线程。线程越多不一定越快。",
            foreground="#555555"
        ).pack(anchor="w", pady=(5, 0))

        action_frame = ttk.Frame(main)
        action_frame.pack(fill="x", pady=(10, 6))

        self.start_btn = ttk.Button(
            action_frame, text="开始批量扫描", command=self.start_scan
        )
        self.start_btn.pack(side="left")
        ttk.Button(action_frame, text="TXT 搜索/文件管理", command=self.open_txt_manager).pack(side="left", padx=4)

        self.stop_btn = ttk.Button(
            action_frame, text="停止（保存断点）", command=self.stop_scan, state="disabled"
        )
        self.stop_btn.pack(side="left", padx=8)

        self.progress = ttk.Progressbar(action_frame, mode="determinate", maximum=100)
        self.progress.pack(side="left", fill="x", expand=True, padx=(12, 8))

        self.progress_label = ttk.Label(action_frame, text="等待开始", width=30)
        self.progress_label.pack(side="right")

        ttk.Label(main, textvariable=self.status_var).pack(anchor="w", pady=(0, 5))

        log_frame = ttk.LabelFrame(main, text="运行日志", padding=6)
        log_frame.pack(fill="both", expand=True)

        self.log_text = tk.Text(
            log_frame, height=16, wrap="none",
            font=("Consolas", 9), state="disabled"
        )
        self.log_text.pack(side="left", fill="both", expand=True)

        log_scroll_y = ttk.Scrollbar(log_frame, orient="vertical", command=self.log_text.yview)
        log_scroll_y.pack(side="right", fill="y")
        self.log_text.configure(yscrollcommand=log_scroll_y.set)

        bottom = ttk.Label(
            main,
            text="输出：目录名.txt（路径|MD5）  |  断点：目录名.md5.sqlite3  |  不需要重算时不要删除 SQLite 文件",
            foreground="#555555"
        )
        bottom.pack(anchor="w", pady=(8, 0))

    def open_txt_manager(self):
        if self.running:
            messagebox.showwarning("提示", "请先停止 MD5 扫描。", parent=self.root)
            return
        from txt_manager import TxtWindow
        window = TxtWindow(self.root, self.roots)
        window.win.grab_set()

    def _append_log(self, text):
        self.log_text.configure(state="normal")
        self.log_text.insert("end", text + "\n")
        self.log_text.see("end")
        self.log_text.configure(state="disabled")

    def add_directory(self):
        if self.running:
            return
        selected = filedialog.askdirectory(
            parent=self.root, title="选择需要扫描的目录", mustexist=True
        )
        if not selected:
            return
        selected = os.path.abspath(os.path.normpath(selected))
        key = norm_path(selected)
        if any(norm_path(item) == key for item in self.roots):
            messagebox.showinfo("提示", "该目录已经添加。", parent=self.root)
            return
        self.roots.append(selected)
        self.listbox.insert("end", selected)

    def remove_selected(self):
        if self.running:
            return
        indices = list(self.listbox.curselection())
        for index in reversed(indices):
            self.listbox.delete(index)
            del self.roots[index]

    def clear_directories(self):
        if self.running:
            return
        self.roots.clear()
        self.listbox.delete(0, "end")

    def _set_controls_running(self, running):
        self.running = running
        state = "disabled" if running else "normal"
        for widget in (
            self.add_btn, self.remove_btn, self.clear_btn,
            self.chunk_combo, self.worker_combo, self.db_combo,
            self.start_btn
        ):
            widget.configure(state=state)
        self.listbox.configure(state=state)
        self.stop_btn.configure(state="normal" if running else "disabled")

    def start_scan(self):
        if self.running:
            return

        roots = [os.path.abspath(os.path.normpath(p)) for p in self.roots if os.path.isdir(p)]
        if not roots:
            messagebox.showwarning("提示", "请先添加有效目录。", parent=self.root)
            return

        # 去重
        unique = []
        seen = set()
        for item in roots:
            key = norm_path(item)
            if key not in seen:
                unique.append(item)
                seen.add(key)
        roots = unique

        db_policy_label = self.db_policy_var.get()
        if "删除" in db_policy_label:
            answer = messagebox.askyesno(
                "二次确认：删除 .db 文件",
                "你选择了删除 .db 文件。\n\n程序将尝试删除所选目录及其子目录中的所有 .db 文件。\n此操作不可撤销，确定继续吗？",
                icon="warning", parent=self.root
            )
            if not answer:
                return
            db_policy = "delete"
        elif "扫描" in db_policy_label:
            db_policy = "include"
        else:
            db_policy = "skip"

        chunk_text = self.chunk_var.get()
        if chunk_text == "256 KB":
            chunk_size = 256 * 1024
        elif chunk_text == "4 MB":
            chunk_size = 4 * 1024 * 1024
        elif chunk_text == "8 MB":
            chunk_size = 8 * 1024 * 1024
        else:
            chunk_size = DEFAULT_CHUNK_SIZE

        workers = int(self.workers_var.get())

        # 父目录/子目录同时选择时会重复扫描，明确提示但不强行改变用户选择。
        overlaps = []
        normalized_roots = [(p, norm_path(p)) for p in roots]
        for i, (a, na) in enumerate(normalized_roots):
            for b, nb in normalized_roots[i + 1:]:
                try:
                    common = os.path.commonpath([na, nb])
                    if common == na or common == nb:
                        if na != nb:
                            overlaps.append((a, b))
                except ValueError:
                    pass

        if overlaps:
            if not messagebox.askyesno(
                "检测到目录包含关系",
                "所选目录中存在父目录/子目录关系。\n两者会分别生成报告，重叠文件可能重复计算。\n\n仍然继续吗？",
                parent=self.root
            ):
                return

        self.stop_event.clear()
        self._set_controls_running(True)
        self.progress.configure(mode="indeterminate")
        self.progress.start(12)
        self.progress_label.configure(text="准备扫描")
        self.status_var.set(f"批量任务启动：{len(roots)} 个目录")

        all_excluded = make_artifact_exclusions(roots)

        self.worker_thread = threading.Thread(
            target=self._worker_main,
            args=(roots, all_excluded, chunk_size, workers, db_policy),
            daemon=True
        )
        self.worker_thread.start()

    def _worker_main(self, roots, all_excluded, chunk_size, workers, db_policy):
        results = []
        try:
            self.msg_queue.put(("log", f"批量任务：{len(roots)} 个目录"))
            self.msg_queue.put(("log", f"参数：分块 {chunk_size // 1024} KB；线程 {workers}；DB 策略 {db_policy}"))
            for index, root_dir in enumerate(roots, 1):
                if self.stop_event.is_set():
                    break
                self.msg_queue.put(("status", f"正在处理第 {index}/{len(roots)} 个目录"))
                result = process_one_root(
                    root_dir, all_excluded, chunk_size, workers,
                    db_policy, self.stop_event, self.msg_queue.put
                )
                results.append(result)
                if result.get("stopped"):
                    break

            stopped = self.stop_event.is_set() or any(r.get("stopped") for r in results)
            self.msg_queue.put(("log", ""))
            self.msg_queue.put(("log", "=" * 68))
            self.msg_queue.put(("log", "批量任务结束" if not stopped else "批量任务已停止"))
            self.msg_queue.put(("log", f"已处理目录数：{len(results)}"))
            successful = sum(int(r.get("success", 0)) for r in results)
            errors = sum(int(r.get("errors", 0)) for r in results)
            total = sum(int(r.get("total", 0)) for r in results)
            self.msg_queue.put(("log", f"累计文件记录：{total:,}；MD5 成功：{successful:,}；失败/变化：{errors:,}"))
            self.msg_queue.put(("finished", stopped, results))
        except Exception as exc:
            self.msg_queue.put(("log", "发生未处理异常：" + repr(exc)))
            self.msg_queue.put(("log", traceback.format_exc()))
            self.msg_queue.put(("finished", True, results))

    def stop_scan(self):
        if self.running:
            self.stop_event.set()
            self.stop_btn.configure(state="disabled")
            self.status_var.set("正在停止：完成当前批次后保存断点……")
            self._append_log("已请求停止，将在当前文件批次完成后停止。")

    def _poll_queue(self):
        try:
            while True:
                item = self.msg_queue.get_nowait()
                kind = item[0]

                if kind == "log":
                    self._append_log(item[1])

                elif kind == "status":
                    self.status_var.set(item[1])

                elif kind == "scan":
                    _, current, _, label = item
                    self.progress.stop()
                    self.progress.configure(mode="indeterminate")
                    self.progress.start(12)
                    self.progress_label.configure(text=f"{current:,} 个")

                elif kind == "progress":
                    _, current, total, label = item
                    self.progress.stop()
                    if total > 0:
                        self.progress.configure(mode="determinate", maximum=max(total, 1))
                        self.progress["value"] = min(current, total)
                    else:
                        self.progress.configure(mode="indeterminate")
                        self.progress.start(12)
                    self.progress_label.configure(text=label[:45])
                    self.status_var.set(label)

                elif kind == "finished":
                    _, stopped, results = item
                    self.progress.stop()
                    self.progress.configure(mode="determinate", maximum=100, value=100)
                    self.progress_label.configure(text="已停止" if stopped else "完成")
                    self._set_controls_running(False)
                    self.status_var.set("任务已停止，断点已保存。" if stopped else "全部目录处理完成。")
                    if stopped:
                        messagebox.showinfo(
                            "任务停止",
                            "扫描已停止。已完成的 MD5 已保存到 SQLite；再次运行会自动续扫。",
                            parent=self.root
                        )
                    else:
                        messagebox.showinfo(
                            "任务完成",
                            f"本批次已处理 {len(results)} 个目录。\n每个目录的 TXT 和 SQLite 断点库均已保存。",
                            parent=self.root
                        )

        except queue.Empty:
            pass

        self.root.after(150, self._poll_queue)

    def _on_close(self):
        if self.running:
            if messagebox.askyesno(
                "任务正在运行",
                "扫描任务仍在运行。是否请求停止并退出？\n当前批次结束后会保存断点。",
                parent=self.root
            ):
                self.stop_event.set()
                self.status_var.set("正在停止，请等待当前批次结束后再关闭窗口。")
                self._append_log("已请求停止。请等待任务完成提示后关闭窗口。")
            return
        self.root.destroy()


def main():
    root = tk.Tk()
    app = MD5BatchApp(root)
    root.mainloop()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        traceback.print_exc()
        try:
            input("\n程序异常，按回车退出……")
        except Exception:
            pass
