# Exact function bodies copied from frozen ac20 cache_import.py.
import hashlib, json, os
from pathlib import Path

def need(condition,message):
    if not condition: raise RuntimeError(message)

def file_sha(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""): h.update(block)
    return h.hexdigest()

def member(root,relative):
    p=Path(relative)
    need(not p.is_absolute() and relative and ".." not in p.parts,"Unsafe member: "+relative)
    path=root/p
    for parent in (path,*path.parents):
        if parent==root.parent: break
        need(not parent.is_symlink(),"Symlink member: "+relative)
    need(path.is_file() and path.resolve().is_relative_to(root.resolve()),"Missing regular member: "+relative)
    return path

def checked(root,pin):
    path=member(root,pin["path"])
    need(path.stat().st_size==pin["bytes"] and file_sha(path)==pin["sha256"],"Hash/size mismatch: "+pin["path"])
    return path

def write_json(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:
        f.write(raw);f.flush();os.fsync(f.fileno())

def replay_key(root,module,toolchain):
    base=root/"lean/.lake/build/lib/lean"/module.replace(".","/")
    h=hashlib.sha256(toolchain.encode())
    for path in (Path(str(base)+".olean"),Path(str(base)+".trace")):
        if path.suffix==".trace" and not path.exists(): continue
        with path.open("rb") as f:
            for block in iter(lambda:f.read(1<<20),b""): h.update(block)
    return h.hexdigest()
