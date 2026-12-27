#!/usr/bin/env python3
import ast,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
BASE=Path("/workspace/scratch/494839441414/runtime_kernel_hosted_validation_20261227")
PINS=json.loads("{\"controller.py\":{\"git_blob\":\"929e82f6d1a1cc39130e77a73a6958a19324d99e\",\"bytes\":80526,\"sha256\":\"9f7897ed4e8f98a7835378bb935cbbed07bb5d112ae2b1608e360aa0a3517250\"},\"tests.py\":{\"git_blob\":\"3868756d874f06d9fefe44d0880e7836148b09bc\",\"bytes\":68219,\"sha256\":\"4dffb5416850f856f54fee37be32b75669ec77e3f4168bbac8ad78c0710a65d9\"},\"RESTORATION.json\":{\"git_blob\":\"0cbeb2b6e70b27d597a2e167a95470a928b4b189\",\"bytes\":181983,\"sha256\":\"8acd57655ade76e4b9ea8e46559fe8ddc40cddce655f3649dc9c5742174f32d1\"},\"OFFICIAL_AUTHENTICATION_BASIS.json\":{\"git_blob\":\"94bde0aed28def17d7f73a6892972297475c6bfc\",\"bytes\":367622,\"sha256\":\"f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e\"}}")
def pin(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
observed={}
for name,expected in PINS.items():
 raw=(BASE/"gate"/name).read_bytes()
 actual=pin(raw)
 if actual!=expected:raise RuntimeError("staged pin mismatch: "+name)
 observed[name]=actual
 if name.endswith(".py"):ast.parse(raw,filename=name)
 elif name.endswith(".json"):json.loads(raw)
out=BASE/"fixture35"
if any(out.iterdir()):raise RuntimeError("fixture output latch already occupied")
tmp=BASE/"fixture-temp";tmp.mkdir()
env=dict(os.environ);env["RUNNER_TEMP"]=str(tmp)
for k in ("GH_TOKEN","GITHUB_TOKEN"):env.pop(k,None)
started={"schema":"p196-kernel-hosted-local-fixture35-started-v1","pins":observed,
 "scope":"Synthetic fixture only; no controller main or Lean subject invocation.",
 "command":["timeout","--signal=TERM","--kill-after=5s","120s",sys.executable,str(BASE/"gate/tests.py"),"--report",str(out/"RESULT.json")],
 "limits":{"seconds":120,"kill_grace_seconds":5,"address_space_bytes":2147483648}}
with (out/"STARTED.json").open("x") as f:f.write(json.dumps(started,indent=2)+"\n")
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))
begin=time.monotonic()
with (out/"STDOUT.txt").open("xb") as stdout,(out/"STDERR.txt").open("xb") as stderr:
 p=subprocess.Popen(started["command"],cwd=BASE,env=env,stdout=stdout,stderr=stderr,preexec_fn=limits,start_new_session=True)
 _,status,usage=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(status)
record={"schema":"p196-kernel-hosted-local-fixture35-process-v1","returncode":p.returncode,"elapsed_seconds":time.monotonic()-begin,
 "peak_rss_kib":usage.ru_maxrss,"stdout":pin((out/"STDOUT.txt").read_bytes()),"stderr":pin((out/"STDERR.txt").read_bytes()),
 "report":pin((out/"RESULT.json").read_bytes()) if (out/"RESULT.json").is_file() else None,
 "Lean_invocations":0,"original_payload_reads":0,"original_artifact_acquisitions":0}
(out/"PROCESS.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record))
if (out/"RESULT.json").is_file():print((out/"RESULT.json").read_text())
sys.exit(p.returncode)
