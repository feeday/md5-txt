import os, re, stat, shutil, hashlib, sqlite3, threading, queue, csv
from pathlib import Path, PureWindowsPath
import ntpath
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

def fuzzy_contains(text, word):
    chars = iter(text)
    for letter in word:
        if letter == '?':
            if next(chars, None) is None:
                return False
        elif letter not in chars:
            return False
    return True


def copy_relative_path(path):
    """Map drive letters and UNC shares to distinct, relative subtrees."""
    if '..' in path.parts or not path.name:
        raise ValueError('路径无效或含上级目录')
    if isinstance(path, PureWindowsPath):
        if path.anchor and not path.is_absolute():
            raise ValueError('请使用完整的盘符或 UNC 路径')
        if path.drive.startswith('\\\\'):
            share = path.drive[2:].split('\\')
            if len(share) != 2 or any(part in ('', '.', '..', '?') for part in share):
                raise ValueError('不支持设备路径')
            path = PureWindowsPath('UNC', *share, *path.parts[1:])
        elif path.drive:
            path = PureWindowsPath(path.drive[0], *path.parts[1:])
        if hasattr(ntpath, 'isreserved'):
            invalid = ntpath.isreserved(str(path))
        else:
            invalid = any(':' in p or p.endswith((' ', '.')) or PureWindowsPath(p).is_reserved()
                          for p in path.parts)
        if invalid:
            raise ValueError('无效的 Windows 文件路径')
    elif path.is_absolute():
        path = Path(*path.parts[1:])
    return path



def read_lines(path):
    with open(path,'rb') as f:
        sample=f.read(65536)
    enc='utf-16' if sample.startswith((b'\xff\xfe',b'\xfe\xff')) else 'utf-8-sig'
    if enc=='utf-8-sig':
        import codecs
        try: codecs.getincrementaldecoder('utf-8-sig')().decode(sample,final=False)
        except UnicodeDecodeError: enc='gb18030'
    with open(path,encoding=enc) as f:
        for line in f:
            line=line.strip()
            if line: yield line

def key(p):
    return os.path.normcase(os.path.normpath(p))

def stamp(p):
    s=os.stat(p,follow_symlinks=False)
    if not stat.S_ISREG(s.st_mode) or getattr(s,'st_file_attributes',0)&1024:
        raise ValueError('不是普通文件')
    return (s.st_size,s.st_mtime_ns,s.st_dev,s.st_ino)

def digest(p,cache):
    st=stamp(p)
    old=cache.get(key(p))
    if old and old[:2]==st[:2]: return old[2]
    h=hashlib.md5()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''): h.update(b)
    if stamp(p)!=st: raise ValueError('文件已变化')
    return h.hexdigest()

def scan(roots,txts,query,fuzzy):
    names=set(); paths=set(); hashes=set(); records=[]; cache={}
    for t in txts:
        for line in read_lines(t):
            p,sep,h=line.partition('|')
            p=p.strip().strip('"')
            if sep and re.fullmatch('[0-9a-fA-F]{32}',h.strip()):
                hashes.add(h.strip().lower())
            elif re.fullmatch('[0-9a-fA-F]{32}',p):
                hashes.add(p.lower()); continue
            if p:
                records.append(p)
                if os.path.isabs(p): paths.add(key(p))
                else: names.add(key(p))
    if not roots:
        for p in dict.fromkeys(records):
            if os.path.isabs(p) and os.path.isfile(p):
                try: yield p,stamp(p)
                except (OSError,ValueError): pass
        return
    for root in roots:
        db=Path(root).parent/(Path(root).name+'.md5.sqlite3')
        if db.is_file():
            try:
                with sqlite3.connect(db.as_uri()+'?mode=ro',uri=True) as c:
                    for p,n,t,h in c.execute("SELECT path,size,mtime_ns,md5 FROM files WHERE status='done'"):
                        cache[key(p)]=(n,t,h)
            except sqlite3.Error: pass
    seen=set()
    for root in roots:
        for folder,dirs,files in os.walk(root,followlinks=False):
            dirs[:]=[d for d in dirs if not os.path.islink(os.path.join(folder,d)) and not getattr(os.lstat(os.path.join(folder,d)),'st_file_attributes',0)&1024]
            for name in files:
                p=os.path.join(folder,name); k=key(p)
                if k in seen: continue
                seen.add(k)
                try:
                    st=stamp(p)
                    match=not txts or k in paths or key(name) in names or key(os.path.relpath(p,root)) in names
                    if not match and hashes: match=digest(p,cache) in hashes
                    if match: yield p,st
                except (OSError,ValueError): continue

class TxtWindow:
    def __init__(self,parent,roots):
        self.win=tk.Toplevel(parent); self.win.title('TXT 搜索 / 批量文件管理'); self.win.geometry('1050x720')
        self.roots=list(roots); self.txts=[]; self.rows=[]; self.visible=[]; self.busy=False; self.q=queue.Queue()
        self.win.protocol('WM_DELETE_WINDOW',lambda: None if self.busy else self.win.destroy())
        bar=ttk.Frame(self.win); bar.pack(fill='x')
        self.buttons=[]
        for label,fn in [('添加源目录',self.addroot),('导入多个TXT',self.addtxt),('清空目录/TXT',self.clear),('扫描匹配',self.start),('复制',lambda:self.act('复制')),('移动',lambda:self.act('移动')),('删除到回收站',lambda:self.act('删除')),('导出TXT',self.export)]:
            b=ttk.Button(bar,text=label,command=fn); b.pack(side='left',padx=2); self.buttons.append(b)
        self.info=tk.StringVar(); ttk.Label(self.win,textvariable=self.info,wraplength=1000).pack(fill='x')
        self.query=tk.StringVar(); self.fuzzy=tk.BooleanVar()
        bar=ttk.Frame(self.win); bar.pack(fill='x')
        ttk.Label(bar,text='搜索关键词：').pack(side='left')
        ttk.Entry(bar,textvariable=self.query).pack(side='left',fill='x',expand=True)
        ttk.Checkbutton(bar,text='模糊搜索',variable=self.fuzzy).pack(side='left')
        ttk.Button(bar,text='筛选',command=self.filter).pack(side='left')
        ttk.Button(bar,text='全选本页',command=lambda:self.list.selection_set(0,'end')).pack(side='left')
        self.list=tk.Listbox(self.win,selectmode='extended',exportselection=False)
        self.list.pack(fill='both',expand=True)
        bar=ttk.Frame(self.win); bar.pack(fill='x')
        self.page=0; self.status=tk.StringVar()
        ttk.Button(bar,text='上一页',command=lambda:self.turn(-1)).pack(side='left')
        ttk.Button(bar,text='下一页',command=lambda:self.turn(1)).pack(side='left')
        ttk.Label(bar,textvariable=self.status).pack(side='left')
        self.refresh(); self.win.after(100,self.poll)
    def refresh(self):
        self.info.set('源目录：'+ '；'.join(self.roots)+'\nTXT：'+'；'.join(self.txts))
    def addroot(self):
        p=filedialog.askdirectory(parent=self.win)
        if p and p not in self.roots: self.roots.append(p); self.refresh()
    def addtxt(self):
        self.txts=list(dict.fromkeys(self.txts+list(filedialog.askopenfilenames(parent=self.win,filetypes=[('TXT','*.txt'),('全部','*.*')])))); self.refresh()
    def clear(self):
        self.roots=[]; self.txts=[]; self.rows=[]; self.refresh(); self.filter()
    def run(self,fn):
        self.busy=True
        for b in self.buttons: b.configure(state='disabled')
        self.status.set('处理中……')
        def work():
            try: self.q.put(('ok',fn()))
            except Exception as e: self.q.put(('error',str(e)))
        threading.Thread(target=work,daemon=True).start()
    def start(self):
        if not self.roots and not self.txts: return
        roots=self.roots[:]; txts=self.txts[:]
        self.run(lambda:('scan',list(scan(roots,txts,'',False))))
    def poll(self):
        try:
            kind,data=self.q.get_nowait()
            self.busy=False
            for b in self.buttons: b.configure(state='normal')
            if kind=='error': messagebox.showerror('错误',data,parent=self.win); self.show()
            elif data[0]=='scan': self.rows=data[1]; self.filter()
            else:
                self.rows=[]; self.filter()
                messagebox.showinfo('完成',data[1],parent=self.win)
        except queue.Empty: pass
        self.win.after(100,self.poll)
    def filter(self):
        q=self.query.get().casefold().split(); fuzzy=self.fuzzy.get()
        self.visible=[r for r in self.rows if all(fuzzy_contains(r[0].casefold(),w) if fuzzy else w in r[0].casefold() for w in q)]
        self.page=0; self.show()
    def turn(self,n):
        self.page=max(0,min(self.page+n,max(0,(len(self.visible)-1)//2000))); self.show()
    def show(self):
        self.list.delete(0,'end')
        for p,_ in self.visible[self.page*2000:(self.page+1)*2000]: self.list.insert('end',p)
        self.status.set(f'匹配 {len(self.visible):,} 条 | 第 {self.page+1} 页 | 每页2000条（全部结果可操作）')
    def export(self):
        p=filedialog.asksaveasfilename(parent=self.win,defaultextension='.txt')
        if p:
            with open(p,'w',encoding='utf-8-sig') as f:
                for path,_ in self.visible: f.write(path+'\n')
    def act(self,mode):
        selected=self.list.curselection()
        rows=[self.visible[self.page*2000+i] for i in selected] if selected else self.visible[:]
        if not rows: return
        dest='' if mode=='删除' else filedialog.askdirectory(parent=self.win)
        if mode!='删除' and not dest: return
        log=filedialog.asksaveasfilename(parent=self.win,defaultextension='.csv',initialfile='TXT操作记录.csv')
        if not log: return
        if any(key(log)==key(p) for p,_ in rows): return
        if not messagebox.askyesno('确认',f'{mode} {len(rows):,} 个文件？未选中时操作全部筛选结果。',parent=self.win): return
        if mode=='删除' and not messagebox.askyesno('再次确认','仅删除到回收站，失败不永久删除。继续？',parent=self.win): return
        def work():
            ok=fail=0
            with open(log,'x',encoding='utf-8-sig',newline='') as f:
                w=csv.writer(f); w.writerow(['操作','源路径','目标','状态'])
                for p,st in rows:
                    target=''
                    try:
                        if stamp(p)!=st: raise ValueError('文件已变化')
                        if mode=='删除':
                            from send2trash import send2trash
                            send2trash(p)
                        else:
                            target=str(Path(dest)/copy_relative_path(Path(p)))
                            if os.path.lexists(target): raise FileExistsError('目标已存在')
                            Path(target).parent.mkdir(parents=True,exist_ok=True)
                            if mode=='移动': 
                                if os.name!='nt': raise ValueError('移动仅支持 Windows')
                                os.rename(p,target)
                            else:
                                with open(p,'rb') as src,open(target,'xb') as dst: shutil.copyfileobj(src,dst)
                        ok+=1; w.writerow([mode,p,target,'成功'])
                    except Exception as e:
                        fail+=1; w.writerow([mode,p,target,str(e)])
                    f.flush()
            return ('action',f'成功 {ok}，失败/跳过 {fail}。日志：{log}。请重新扫描。')
        self.run(work)
