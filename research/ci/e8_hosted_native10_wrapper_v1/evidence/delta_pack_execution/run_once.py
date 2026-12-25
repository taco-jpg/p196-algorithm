#!/usr/bin/env python3
"""One authorized metadata-only invocation of the unchanged dd5 packer."""
import hashlib
import json
import os
import pathlib
import resource
import signal
import subprocess
import time

ROOT = pathlib.Path("/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling/native10_delta_pack_v1")
REQUEST = ROOT / "PACK_REQUEST.json"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def write_once(p,o):
    with p.open("x") as f:
        f.write(json.dumps(o,indent=2)+"\n")
if not __debug__:
    raise RuntimeError("Python optimization is prohibited.")
assert sha(REQUEST) == "227b3f550e809780fd90114e5a23ea705f1ae7006b052cbbbc05e6c48fa089a9"
r=json.loads(REQUEST.read_bytes())
assert sha(pathlib.Path(r["argv"][1])) == r["producer"]["sha256"]
assert not os.path.lexists(r["argv"][r["argv"].index("--output")+1])
affinity=sorted(os.sched_getaffinity(0))[:1]
assert len(affinity)==1
def controls():
    os.setsid()
    os.sched_setaffinity(0,affinity)
    resource.setrlimit(resource.RLIMIT_AS,(r["address_space_bytes"],r["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU,(r["cpu_limit_seconds"],r["cpu_limit_seconds"]))
record={**r,"status":"STARTED","cpu_affinity":affinity,"runner_sha256":sha(pathlib.Path(__file__))}
write_once(ROOT/"INVOCATION_STARTED.json",record)
started=time.monotonic()
p=None
try:
    with (ROOT/"stdout.log").open("xb") as out,(ROOT/"stderr.log").open("xb") as err:
        p=subprocess.Popen(r["argv"],cwd="/",stdout=out,stderr=err,preexec_fn=controls)
        try:
            code=p.wait(timeout=r["wall_limit_seconds"])
            timeout=False
        except subprocess.TimeoutExpired:
            os.killpg(p.pid,signal.SIGKILL)
            code=p.wait()
            timeout=True
    record.update(status="PASSED" if code==0 and not timeout else "FAILED_PRESERVED_NO_RETRY",
                  exit_code=code,wall_timeout=timeout,seconds=time.monotonic()-started)
except BaseException as e:
    if p is not None and p.poll() is None:
        os.killpg(p.pid,signal.SIGKILL)
        p.wait()
    record.update(status="INVOCATION_ERROR_PRESERVED_NO_RETRY",error=repr(e),seconds=time.monotonic()-started)
for name in ("stdout.log","stderr.log"):
    q=ROOT/name
    if q.exists():record[name]={"sha256":sha(q),"bytes":q.stat().st_size}
write_once(ROOT/"INVOCATION.json",record)
print(json.dumps(record,indent=2))
raise SystemExit(0 if record["status"]=="PASSED" else 1)

