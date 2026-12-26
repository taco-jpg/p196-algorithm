from pathlib import Path
import hashlib, json, os, resource, subprocess, time
B = Path(__file__).resolve().parent
P = B / "width31_diagnostic"
P.mkdir(exist_ok=True)
W = B / "work"
module = "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne"
source = W / (module.replace(".", "/") + ".lean")
original = source.read_text()
digest = lambda b: hashlib.sha256(b).hexdigest()
assert digest(original.encode()) == "66f63ce9133286e618751dbd12d9d08512263b11eba7d31b6bff806679301430"
assert original.count("set_option maxHeartbeats 4000000") == 1
probe = original.replace("set_option maxHeartbeats 4000000", "set_option maxHeartbeats 200000")
(P / "original.lean.txt").write_text(original)
(P / "low-heartbeat.lean.txt").write_text(probe)
probe_path = P / "LowHeartbeat.lean"
probe_path.write_text(probe)
old = json.loads((B / "EXPECTED_IMPORTS.json").read_text())
records = json.loads((B / "RUN_PROGRESS.json").read_text())["module_records"]
pins = {}
for name, d in old.items():
    for suffix, key in [(".lean","source_sha256"),(".olean","object_sha256"),(".trace","trace_sha256")]:
        if key in d:pins[str(W / (name.replace(".","/")+suffix))] = d[key]
for name, d in records.items():
    if d["status"] in ["PASS_LOCAL_FULL_TYPE_DIAGNOSTIC","REUSED_EXACT_R1_LOCAL_FULL2_DIAGNOSTIC"]:
        pins[str(W / (name.replace(".","/")+".lean"))] = d["source_sha256"]
        pins[str(W / (name.replace(".","/")+".olean"))] = d["object_sha256"]
def verify():
    for path, expected in pins.items():assert digest(Path(path).read_bytes()) == expected, path
verify()
R = Path("/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime")
lean = R / "toolchain/bin/lean"
assert digest(lean.read_bytes()) == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
env = os.environ.copy()
env.update(LEAN_PATH=str(W.resolve()), LEAN_SYSROOT=str(R/"toolchain"), LEAN_NUM_THREADS="1", PATH=str(lean.parent)+os.pathsep+env.get("PATH",""))
def caps():
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_CPU,(120,120))
command = [str(lean),"-DwarningAsError=true","-j1",str(probe_path.resolve())]
preparation = {"status":"BOUNDED_DIAGNOSTIC_ONLY","module":module,"original_sha256":digest(original.encode()),"probe_sha256":digest(probe.encode()),"sole_source_delta":"maxHeartbeats 4000000 to200000","memory_bytes":8589934592,"cpu_seconds":120,"wall_seconds":120,"threads":1,"object_export_requested":False,"old_native":0,"input_pins":pins,"command":command}
(P/"PREPARATION.json").write_text(json.dumps(preparation,indent=2)+"\n")
log=P/"low-heartbeat.log"
assert not log.exists()
start=time.monotonic()
with log.open("wb")as out:
    process=subprocess.Popen(command,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
    try:code=process.wait(timeout=120)
    except subprocess.TimeoutExpired:process.kill();process.wait();code=124
verify()
result={**preparation,"status":"DIAGNOSTIC_FINISHED_NO_ACCEPTANCE","exit_code":code,"seconds":time.monotonic()-start,"log_bytes":log.stat().st_size,"log_sha256":digest(log.read_bytes()),"old_and_prior_pass_inputs_unchanged":True}
(P/"RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items()if k!="input_pins"}),flush=True)
