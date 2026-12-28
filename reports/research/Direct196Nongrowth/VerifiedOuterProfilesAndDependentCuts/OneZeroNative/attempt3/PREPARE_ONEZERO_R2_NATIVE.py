import json,pathlib,hashlib,os,subprocess,sys
BASE=pathlib.Path("/workspace/scratch/p196-direct386-original8-L-native-v105")
old=BASE/"modules/NongrowingOneZeroReflectedBounds/attempt-0002"
root=BASE/"modules/NongrowingOneZeroReflectedBounds/attempt-0003"
payload=json.loads((BASE/"ONEZERO_R2_PAYLOAD.json").read_text())
def pin(p):
    p=pathlib.Path(p); n=p.stat().st_size
    sh=hashlib.sha256(); gh=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
    with p.open("rb") as f:
        while True:
            b=f.read(1024*1024)
            if not b: break
            sh.update(b);gh.update(b)
    return {"path":str(p),"bytes":n,"sha256":sh.hexdigest(),"git_blob":gh.hexdigest()}
def write(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("x") as f:f.write(s)
def js(p,d):write(p,json.dumps(d,indent=2,ensure_ascii=False)+"\n")
prior=json.loads((old/"RESULT.json").read_text())
pp=pin(old/"RESULT.json")
assert pp["git_blob"]==payload["prior_result_git_blob"],pp
assert prior["status"]=="FAILED_COMPILE" and not prior["outputs"]
assert prior["active_seconds"]==300.00043236100464
assert prior["cleanup_seconds"]==0.02537598498747684
d=json.loads((old/"INPUT.json").read_text())
root.mkdir(parents=True,exist_ok=False)
module=d["module"]; rel=pathlib.Path(*module.split(".")).with_suffix(".lean")
sp=root/"sources"/rel
ap=root/"audit/ImportedAudit.lean"
write(sp,payload["source"]);write(ap,d["audit"])
assert pin(sp)["git_blob"]==payload["source_git_blob"]
assert pin(sp)["sha256"]==payload["source_sha256"]
assert pin(ap)["git_blob"]=="ee263f8999d46c1d516d5ffce1dd4e82ed7e537c"
foundation=pathlib.Path("P196/Foundations/LychrelDigitSums")
ds=root/"sources"/foundation.with_suffix(".lean")
do=root/"objects"/foundation.with_suffix(".olean")
for src,dst in [(old/"sources"/foundation.with_suffix(".lean"),ds),(old/"objects"/foundation.with_suffix(".olean"),do)]:
    dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
assert pin(ds)["sha256"]==d["dependency"]["sourceSHA256"]
assert pin(do)["sha256"]==d["dependency"]["objectSHA256"]
os.link(old/"RUN.py",root/"RUN.py")
assert pin(root/"RUN.py")["git_blob"]=="8fc96f41376067df4b98e34bbe9bed763812cfbe"
d["root"]=str(root);d["source"]=payload["source"];d["sourcePin"]=pin(sp);d["auditPin"]=pin(ap)
d["claim"]=payload["claim"]
d["bounds"]={"cumulative_active_seconds":prior["active_seconds"]+payload["extra_active_seconds"],"replay_seconds":payload["replay_seconds"],"cleanup_seconds":5}
d["prior_native_calls"]=3
d["prior_native_charges"]={"active_seconds":prior["active_seconds"],"cleanup_seconds":prior["cleanup_seconds"],"result":pp,"retained":True}
d["source_revision"]="R2 replaces three nine-field rcases by the same 27 projections; exact delta "+payload["source_delta"]+"; two flushed diagnostic markers; full15 and audit literal. No claimed speedup."
d["additional_allowance"]={"active_seconds":300,"replay_seconds":120,"authority":"Root370 explicit collaboration authorization after recovered1315105e; same f1 renewed through1798500064115"}
js(root/"INPUT.json",d)
m={"schema":"direct386-native-materialization-v1","root":str(root),"source":pin(sp),"audit":pin(ap),"dependency_source":pin(ds),"dependency_object":pin(do),"additional_dependencies":[],"provider_builds":0,"native_processes":0,"hardlink_only":True}
js(root/"MATERIALIZATION.json",m)
subprocess.run([sys.executable,str(root/"RUN.py"),str(root),"prepare"],check=True)
print(json.dumps({"root":str(root),"source":pin(sp),"audit":pin(ap),"input":pin(root/"INPUT.json"),"plan":pin(root/"PLAN.json"),"materialization":pin(root/"MATERIALIZATION.json"),"native_calls":0},indent=2))
