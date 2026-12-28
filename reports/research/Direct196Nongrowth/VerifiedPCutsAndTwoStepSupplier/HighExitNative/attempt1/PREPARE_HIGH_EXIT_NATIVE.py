import json,pathlib,hashlib,os,subprocess,sys
BASE=pathlib.Path("/workspace/scratch/p196-direct386-original8-L-native-v105")
old=BASE/"modules/NongrowingOneZeroReflectedBounds/attempt-0003"
payload=json.loads((BASE/"HIGH_EXIT_PAYLOAD.json").read_text());root=pathlib.Path(payload["root"])
def pin(p):
    p=pathlib.Path(p);n=p.stat().st_size;sh=hashlib.sha256();gh=hashlib.sha1(b"blob "+str(n).encode()+b"\0")
    with p.open("rb") as f:
        while True:
            b=f.read(1024*1024)
            if not b:break
            sh.update(b);gh.update(b)
    return {"path":str(p),"bytes":n,"sha256":sh.hexdigest(),"git_blob":gh.hexdigest()}
def write(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open("x") as f:f.write(s)
def js(p,d):write(p,json.dumps(d,indent=2,ensure_ascii=False)+"\n")
def link(src,dst,expected):
    dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst);x=pin(dst)
    assert x["sha256"]==expected["sha256"] and x["git_blob"]==expected["git_blob"],x
    return x
d=json.loads((old/"INPUT.json").read_text());m0=json.loads((old/"MATERIALIZATION.json").read_text())
root.mkdir(parents=True,exist_ok=False)
rel=pathlib.Path(*payload["module"].split(".")).with_suffix(".lean")
sp=root/"sources"/rel;ap=root/"audit/ImportedAudit.lean"
write(sp,payload["source"]);write(ap,payload["audit"])
assert pin(sp)["git_blob"]==payload["sourcePin"]["git_blob"]
assert pin(ap)["git_blob"]==payload["auditPin"]["git_blob"]
dep_rel=pathlib.Path("P196/Foundations/LychrelDigitSums")
ds=link(m0["dependency_source"]["path"],root/"sources"/dep_rel.with_suffix(".lean"),m0["dependency_source"])
do=link(m0["dependency_object"]["path"],root/"objects"/dep_rel.with_suffix(".olean"),m0["dependency_object"])
additional=[]
for x in payload["additional_dependencies"]:
    r=pathlib.Path(*x["module"].split("."))
    s=link(x["source"]["path"],root/"sources"/r.with_suffix(".lean"),x["source"])
    o=link(x["object"]["path"],root/"objects"/r.with_suffix(".olean"),x["object"])
    additional.append({"module":x["module"],"source":s,"object":o,"authority":x["authority"]})
os.link(old/"RUN.py",root/"RUN.py");assert pin(root/"RUN.py")["git_blob"]=="8fc96f41376067df4b98e34bbe9bed763812cfbe"
for k in ["module","source","audit","claim","bounds","endpoints","source_revision","source_peer","source_author_package"]:d[k]=payload[k]
d["root"]=str(root);d["sourcePin"]=pin(sp);d["auditPin"]=pin(ap)
d["prior_native_calls"]=0;d["prior_native_charges"]=None
d.pop("additional_allowance",None)
d["source_origin"]=payload["source_origin"]
d["prior_external_native_history"]=payload["prior_external_native_history"]
js(root/"INPUT.json",d)
m={"schema":"direct386-native-materialization-v1","root":str(root),"source":pin(sp),"audit":pin(ap),"dependency_source":ds,"dependency_object":do,"additional_dependencies":additional,"provider_builds":0,"native_processes":0,"hardlink_only":True}
js(root/"MATERIALIZATION.json",m)
subprocess.run([sys.executable,str(root/"RUN.py"),str(root),"prepare"],check=True)
print(json.dumps({"root":str(root),"input":pin(root/"INPUT.json"),"plan":pin(root/"PLAN.json"),"materialization":pin(root/"MATERIALIZATION.json"),"native_calls":0},indent=2))
