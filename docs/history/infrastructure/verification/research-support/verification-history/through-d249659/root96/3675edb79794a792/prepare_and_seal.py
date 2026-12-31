#!/usr/bin/env python3
"""Pure CPU6 preparation entry point; never dispatch a native proof action."""
from pathlib import Path
import hashlib,json,runpy,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
capsule=json.loads((W/"capsule_inputs.json").read_bytes())
for e in capsule["files"]:
    b=(W/e["relative_path"]).read_bytes()
    assert len(b)==e["bytes"] and hashlib.sha256(b).hexdigest()==e["sha256"]
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==e["git_blob"]
for filename in ("prepare_recovery.py","preflight.py","seal_controls.py"):
    runpy.run_path(str(W/filename),run_name="__main__")
