#!/usr/bin/env python3
"""Inactive fixed suppliers entry; full local binding is mandatory."""
from pathlib import Path
import hashlib
import importlib.util
import stat
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
EXPECTED = {"bytes":38937,"sha256":"bd1be98a5d5e08403bd50aeba5710fd84fff4b26c59a4c9f748575a62147ef65","git_blob":"feb05e60936ff3eb93ebeee8880ee3a4c6b0548d"}
path = HERE / "cohort_runtime.py"
for item in reversed([path.parent, *path.parent.parents]):
    if not item.is_dir() or item.is_symlink():
        raise RuntimeError("Unsafe cohort helper parent")
before = path.lstat()
if not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != EXPECTED["bytes"]:
    raise RuntimeError("Wrong cohort helper size/type")
raw = path.read_bytes()
actual = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(raw))+"\0").encode()+raw).hexdigest()}
after = path.lstat()
if actual != EXPECTED or (before.st_dev,before.st_ino,before.st_mode,before.st_size,before.st_mtime_ns,before.st_ctime_ns,before.st_nlink) != (after.st_dev,after.st_ino,after.st_mode,after.st_size,after.st_mtime_ns,after.st_ctime_ns,after.st_nlink):
    raise RuntimeError("Cohort helper changed")
spec = importlib.util.spec_from_file_location("p196_freebit55_fixed_runtime",path)
module = importlib.util.module_from_spec(spec)
exec(compile(raw,str(path),"exec"),module.__dict__)
if __name__ == "__main__":
    raise SystemExit(module.main("suppliers","suppliers.scope.json",{"bytes":48151,"sha256":"d4391522f8a60f91c8cf1fa54293b80dfb4604ed8923e716603bf1e3545441d4","git_blob":"6398ba94de5fe75e112061eb4fa17b4f8c08ee8f"},"suppliers.py"))
