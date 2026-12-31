#!/usr/bin/env python3
"""Read-only exact runtime verification; never invokes Lean or its checker."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import stat
import subprocess
import time

OUT=Path("/workspace/scratch/5c8c105226cc/fresh_restore")
TOOLCHAIN=Path("/workspace/scratch/5c8c105226cc/fresh_restore/runtime/lean-4.19.0-linux")
CHECKER=Path("/workspace/scratch/5c8c105226cc/fresh_restore/runtime/checker_git")
MANIFEST=Path("/workspace/scratch/5c8c105226cc/fresh_restore/inputs/STANDARD_LIBRARY_PINS.json")
EXPECTED_MANIFEST=(298950,"3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124","126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6")
REVISION="e11f65c651edd58d68ba260015d2bfde5102cd7f"
def identity(raw):
    return (len(raw),hashlib.sha256(raw).hexdigest(),hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest())
def inspect(path):
    before=path.lstat()
    if not stat.S_ISREG(before.st_mode) or path.is_symlink():
        raise RuntimeError("not a regular exact input: "+str(path))
    h=hashlib.sha256(); g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0"); count=0
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""):
            h.update(chunk);g.update(chunk);count+=len(chunk)
    after=path.lstat()
    if (before.st_size,before.st_mtime_ns,before.st_ino)!=(after.st_size,after.st_mtime_ns,after.st_ino):
        raise RuntimeError("input changed during read: "+str(path))
    return {"bytes":count,"sha256":h.hexdigest(),"git_blob":g.hexdigest(),"permissions":stat.S_IMODE(after.st_mode),"path":str(path)}
start=time.monotonic_ns()
raw=MANIFEST.read_bytes()
if identity(raw)!=EXPECTED_MANIFEST: raise RuntimeError("original standard manifest mismatch")
pins=json.loads(raw)
if len(pins["files"])!=1471 or len({r["path"] for r in pins["files"]})!=1471:
    raise RuntimeError("wrong original standard scope")
observations=[];failures=[]
for row in pins["files"]:
    rel=PurePosixPath(row["path"])
    if rel.is_absolute() or ".." in rel.parts: raise RuntimeError("unsafe standard input path")
    path=TOOLCHAIN/rel
    try:
        got=inspect(path)
        ok=all(got[k]==row[k] for k in ("bytes","sha256","permissions"))
        observations.append({"kind":"original_standard_input","expected":row,"actual":got,"pass":ok})
        if not ok: failures.append({"path":str(path),"reason":"exact identity or mode differs"})
    except Exception as error:
        observations.append({"kind":"original_standard_input","expected":row,"pass":False,"error":str(error)})
        failures.append({"path":str(path),"reason":str(error)})
runtime=[
 (TOOLCHAIN/"bin/lean",8880,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"),
 (TOOLCHAIN/"lib/lean/libleanshared.so",153918616,"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
 (TOOLCHAIN/"lib/lean/libleanshared_1.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
 (TOOLCHAIN/"lib/lean/libInit_shared.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
 (CHECKER/".lake/build/bin/lean4checker",154840392,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9")
]
for path,size,sha in runtime:
    try:
        got=inspect(path);ok=got["bytes"]==size and got["sha256"]==sha
        observations.append({"kind":"original_runtime_identity","expected":{"bytes":size,"sha256":sha},"actual":got,"pass":ok})
        if not ok: failures.append({"path":str(path),"reason":"original runtime identity differs"})
    except Exception as error:
        failures.append({"path":str(path),"reason":str(error)})
git_env={k:os.environ[k] for k in ("PATH","HOME","LANG","LC_ALL") if k in os.environ}
git_env.update({"GIT_OPTIONAL_LOCKS":"0","GIT_TERMINAL_PROMPT":"0"})
def git(*args):
    r=subprocess.run(["git","-C",str(CHECKER),*args],env=git_env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30,check=False)
    if r.returncode: raise RuntimeError("read-only checker Git metadata failed: "+r.stderr.decode(errors="replace"))
    return r.stdout
source=[]
try:
    head=git("rev-parse","HEAD").decode().strip()
    if head!=REVISION: failures.append({"path":str(CHECKER),"reason":"official source HEAD differs","actual":head})
    for line in git("ls-tree","-r",REVISION).decode().splitlines():
        meta,name=line.split("\t",1);mode,kind,oid=meta.split()
        if kind!="blob" or mode not in ("100644","100755"): raise RuntimeError("unexpected official checker source entry")
        got=inspect(CHECKER/name);ok=got["git_blob"]==oid and got["permissions"]==int(mode[-3:],8)
        source.append({"path":name,"expected_git_blob":oid,"expected_mode":mode,"actual":got,"pass":ok})
        if not ok: failures.append({"path":str(CHECKER/name),"reason":"official checker source file differs"})
except Exception as error:
    failures.append({"path":str(CHECKER),"reason":str(error)})
report={"schema":"p196.a0.recovered-runtime-readonly-verification.v1",
        "status":"PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE" if not failures else "FAILED_PRESERVED",
        "toolchain":str(TOOLCHAIN),"checker_root":str(CHECKER),"standard_manifest":{"bytes":EXPECTED_MANIFEST[0],"sha256":EXPECTED_MANIFEST[1],"git_blob":EXPECTED_MANIFEST[2],"origin":pins["origin"]},
        "expected_standard_inputs":1471,"runtime_identity_inputs":5,"official_checker_revision":REVISION,
        "records":observations,"official_checker_source_records":source,"failures":failures,
        "elapsed_ns":time.monotonic_ns()-start,"file_reads":len(observations)+len(source),
        "lean_invocations":0,"checker_invocations":0,"provider_builds":0,"provider_replays":0,
        "qualification":"Exact byte/mode custody only. Neither runtime executable was invoked. No new source or provider verification is claimed."}
(OUT/"RUNTIME_READINESS.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"standard_inputs":1471,"runtime_identity_inputs":5,"checker_source_files":len(source),"failed":len(failures),"failures":failures,"elapsed_ns":report["elapsed_ns"],"report":str(OUT/"RUNTIME_READINESS.json"),"native_actions":0}),flush=True)
raise SystemExit(0 if not failures else 1)
