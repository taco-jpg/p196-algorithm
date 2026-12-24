#!/usr/bin/env python3
"""Strict isolated Lean proof gate; accepted dependencies are imported unchanged."""
from pathlib import Path
import os, sys, json, hashlib, time, resource, subprocess, gzip, base64
root=Path(sys.argv[1]).resolve()
module=sys.argv[2]
tag=sys.argv[3]
evidence=root/"evidence"/tag
evidence.mkdir(parents=True,exist_ok=False)
toolchain=Path("/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain")
checker=Path("/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker")
source=root/(module.replace(".","/")+".lean")
obj=source.with_suffix(".olean")
audit=evidence/"Audit.lean"
endpoints=sys.argv[4:]
audit.write_text("import "+module+"\n"+"".join("#print axioms "+x+"\n" for x in endpoints))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
env=dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1",PATH=str(toolchain/"bin")+os.pathsep+os.environ.get("PATH",""))
report={"schema":"p196-r5-isolated-gate-1","module":module,"source_sha256":sha(source),"source_bytes":source.stat().st_size,"limits":{"address_space":8*1024**3,"cpu_seconds":1200,"wall_seconds":1210},"stages":[],"status":"RUNNING","endpoints":endpoints}
def save():
    (evidence/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
save()
commands=[("compile",[str(toolchain/"bin/lean"),"-j1","-DwarningAsError=true","-o",str(obj),str(source)]),("replay",[str(checker),module]),("audit",[str(toolchain/"bin/lean"),"-j1","-DwarningAsError=true",str(audit)])]
for phase,command in commands:
    start=time.monotonic()
    with (evidence/(phase+".stdout.log")).open("wb") as out, (evidence/(phase+".stderr.log")).open("wb") as err:
        try:
            p=subprocess.run(command,cwd=root,env=env,stdout=out,stderr=err,preexec_fn=limits,timeout=1210)
            code=p.returncode
        except subprocess.TimeoutExpired:
            code="WALL_TIMEOUT"
    record={"phase":phase,"command":command,"cwd":str(root),"exit_code":code,"seconds":time.monotonic()-start,"stdout_sha256":sha(evidence/(phase+".stdout.log")),"stderr_sha256":sha(evidence/(phase+".stderr.log"))}
    report["stages"].append(record)
    print(json.dumps(record),flush=True)
    if code!=0:
        report["status"]="FAILED";save();sys.exit(1)
    save()
report["status"]="PASSED"
report["object_sha256"]=sha(obj)
report["object_bytes"]=obj.stat().st_size
report["checker_sha256"]=sha(checker)
report["compiler_sha256"]=sha(toolchain/"bin/lean")
save()
(evidence/"object.olean.gz.b64").write_text(base64.b64encode(gzip.compress(obj.read_bytes(),mtime=0)).decode()+"\n")
print(json.dumps({"status":"PASSED","receipt":str(evidence/"receipt.json"),"object_sha256":report["object_sha256"]}),flush=True)
