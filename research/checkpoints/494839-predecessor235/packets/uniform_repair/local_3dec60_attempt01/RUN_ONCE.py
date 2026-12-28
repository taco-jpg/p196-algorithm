from pathlib import Path
import hashlib, json, os, re, resource, signal, subprocess, time

ROOT = Path("/workspace/scratch/494839441414")
ATTEMPT = ROOT / "frontier_pending/std_arithmetic_repair/local_3dec60_attempt01"
SOURCE = ROOT / "frontier_pending/std_arithmetic_repair/source03/Terminal76NextBaseArithmetic.lean"
IDENTITY = ROOT / "runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json"
LEAN = ROOT / "runtime_cache/official_lean4_19_0/lean-4.19.0-linux/bin/lean"
MODULE = "P196.W20ScalarT240.Terminal76NextBaseArithmetic"
SOURCE_PIN = {"git_blob":"3dec6032a752c0a9f4f225a5ae0d5ceb0496afe5","bytes":3958,"sha256":"7dc2b78ef1dc56e2903bb49b2146e5b916bdf83927ef2b498f2519478f83fb25"}
LEAN_PIN = {"git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d","bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}
LIMIT_SECONDS = 1200
LIMIT_BYTES = 6 * 1024**3
PRINTS = ["phase79_second_cover","phase78_second_cover","phase77_second_cover","phase76_third_cover","late_return_cover","midrange_return_chain"]
EXPECTED_NAMES = ["W20ScalarT240.Terminal76NextBaseArithmetic."+n for n in PRINTS]
ALLOWED_AXIOMS = {"propext","Classical.choice","Quot.sound"}

def pin_bytes(b):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),
            "bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}

def write_json(path, value):
    b=(json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()
    path.write_bytes(b)
    assert path.read_bytes()==b
    return pin_bytes(b)

source_bytes=SOURCE.read_bytes()
assert pin_bytes(source_bytes)==SOURCE_PIN, "source identity"
assert pin_bytes(LEAN.read_bytes())==LEAN_PIN, "official executable identity"
identity_bytes=IDENTITY.read_bytes()
identity=json.loads(identity_bytes)
assert identity["executable"]==LEAN_PIN, "hydration executable binding"
assert identity["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
assert identity["unpacked_members"]==5066
ATTEMPT.mkdir(parents=True,exist_ok=True)
marker=ATTEMPT/"CONSUMED.json"
assert not marker.exists(), "attempt already consumed; no retry"
work=ATTEMPT/"work"
src=work/"P196/W20ScalarT240/Terminal76NextBaseArithmetic.lean"
src.parent.mkdir(parents=True,exist_ok=True)
src.write_bytes(source_bytes)
assert src.read_bytes()==source_bytes
obj=ATTEMPT/"Terminal76NextBaseArithmetic.olean"
assert not obj.exists(), "output must be fresh"
stdout=ATTEMPT/"STDOUT.txt"
stderr=ATTEMPT/"STDERR.txt"
assert not stdout.exists() and not stderr.exists(), "logs must be fresh"
(ATTEMPT/"OFFICIAL_LEAN_RUNTIME_IDENTITY.json").write_bytes(identity_bytes)
command=[str(LEAN),"-j1","-o",str(obj),"P196/W20ScalarT240/Terminal76NextBaseArithmetic.lean"]
intent={"schema":"p196-local-source-single-invocation-consumed-v1",
        "attempt":"uniform-arithmetic-3dec60-local-attempt01",
        "status":"CONSUMED_BEFORE_SINGLE_COMPILER_INVOCATION",
        "source":SOURCE_PIN,"module":MODULE,"executable":LEAN_PIN,
        "hydration_receipt":pin_bytes(identity_bytes),"command":command,
        "wall_limit_seconds":LIMIT_SECONDS,"address_space_limit_bytes":LIMIT_BYTES,
        "old_source_replays":0,"original_endpoint_requests":0,
        "owner":"frontier_audit","authorization":"Root-directed uniform arithmetic repair; distinct SOURCE03 after retained SOURCE02 failure"}
encoded=(json.dumps(intent,ensure_ascii=False,indent=2)+"\n").encode()
fd=os.open(marker,os.O_WRONLY|os.O_CREAT|os.O_EXCL,0o644)
with os.fdopen(fd,"wb") as f: f.write(encoded); f.flush(); os.fsync(f.fileno())
assert marker.read_bytes()==encoded
start=time.monotonic()
started_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())
rc=None; termination=None; launch_error=None; proc=None
env=dict(os.environ)
for key in ["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT"]:
    env.pop(key,None)
def set_limits():
    resource.setrlimit(resource.RLIMIT_AS,(LIMIT_BYTES,LIMIT_BYTES))
try:
    with stdout.open("wb") as out, stderr.open("wb") as err:
        proc=subprocess.Popen(command,cwd=str(work),env=env,stdout=out,stderr=err,
                              start_new_session=True,preexec_fn=set_limits)
        try:
            rc=proc.wait(timeout=LIMIT_SECONDS)
        except subprocess.TimeoutExpired:
            termination="WALL_LIMIT"
            os.killpg(proc.pid,signal.SIGKILL)
            rc=proc.wait()
except BaseException as exc:
    launch_error=repr(exc)
    if proc is not None and proc.poll() is None:
        os.killpg(proc.pid,signal.SIGKILL)
        rc=proc.wait()
elapsed=time.monotonic()-start
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
out_bytes=stdout.read_bytes() if stdout.exists() else b""
err_bytes=stderr.read_bytes() if stderr.exists() else b""
out_text=out_bytes.decode("utf-8",errors="replace")
audits=[]
for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out_text,re.S):
    axioms=[a.strip() for a in match.group(2).split(",") if a.strip()]
    audits.append({"declaration":match.group(1),"axioms":axioms})
names_ok=[a["declaration"] for a in audits]==EXPECTED_NAMES
axioms_ok=names_ok and all(set(a["axioms"])<=ALLOWED_AXIOMS for a in audits)
object_pin=pin_bytes(obj.read_bytes()) if obj.exists() else None
if launch_error:
    status="LOCAL_INVOCATION_ERROR_CONSUMED"
elif termination:
    status="LOCAL_COMPILER_TIMEOUT"
elif rc!=0:
    status="LOCAL_OFFICIAL_COMPILE_FAILED"
elif not axioms_ok:
    status="LOCAL_OFFICIAL_AXIOM_AUDIT_FAILED"
elif object_pin is None:
    status="LOCAL_OFFICIAL_OBJECT_MISSING"
else:
    status="LOCAL_OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
result={"schema":"p196-local-official-source-result-v1","status":status,
        "attempt":intent["attempt"],"module":MODULE,"source":SOURCE_PIN,
        "consumed":pin_bytes(encoded),"executable":LEAN_PIN,
        "hydration_receipt":pin_bytes(identity_bytes),
        "execution":{"command":command,"cwd":str(work),"started_utc":started_utc,
                     "elapsed_seconds":elapsed,"returncode":rc,"termination":termination,
                     "launch_error":launch_error,"wall_limit_seconds":LIMIT_SECONDS,
                     "address_space_limit_bytes":LIMIT_BYTES,"peak_rss_kib":usage.ru_maxrss,
                     "user_seconds":usage.ru_utime,"system_seconds":usage.ru_stime,
                     "stdout":pin_bytes(out_bytes),"stderr":pin_bytes(err_bytes)},
        "printed_axioms":audits,"expected_prints":EXPECTED_NAMES,
        "print_names_exact":names_ok,"standard_axioms_only":axioms_ok,
        "object":object_pin,"object_path":str(obj) if object_pin else None,
        "compiler_invocations":1,"old_source_replays":0,"original_endpoint_requests":0,
        "predicate_query_invocations":0,"canonical_modules_changed":False}
result_pin=write_json(ATTEMPT/"RESULT.json",result)
print(json.dumps({"status":status,"result":result_pin,"elapsed_seconds":elapsed,
                  "returncode":rc,"stdout":result["execution"]["stdout"],
                  "stderr":result["execution"]["stderr"],"object":object_pin,
                  "print_count":len(audits),"attempt_path":str(ATTEMPT)}))
