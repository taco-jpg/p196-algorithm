import pathlib,sys,os,subprocess,hashlib,json,time,re,resource
p=pathlib.Path(__file__).resolve().parent
lean="/workspace/scratch/b18db2e8ff6b/work/runtime/lean/bin/lean"
checker="/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker"
env={**os.environ,"LEAN_PATH":str(p)+":"+str(p/"providers"),"LEAN_NUM_THREADS":"1"}
env["PATH"]=str(pathlib.Path(lean).parent)+":"+os.environ["PATH"]
def limited():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
for name in sys.argv[1:]:
    src=p/(name+".lean");body=src.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b",body):raise SystemExit("forbidden token in "+name)
    endpoints=re.findall(r"^theorem\s+(\w+)",body,re.M)
    audit="import "+name+"\n"+"\n".join("#check Fusion196.Relative."+x+"\n#print axioms Fusion196.Relative."+x for x in endpoints)+"\n"
    (p/("Audit"+name+".lean")).write_text(audit)
    hist=p/"evidence"/name;hist.mkdir(parents=True,exist_ok=True)
    num=1
    while (hist/str(num)).exists():num+=1
    logs=hist/str(num);logs.mkdir()
    (logs/(name+".lean.in")).write_bytes(src.read_bytes())
    commands=[("compile",[lean,"-j1","-s131072","-DwarningAsError=true","-o",name+".olean",name+".lean"]),("replay",[checker,"-v",name]),("audit",[lean,"-j1","-DwarningAsError=true","Audit"+name+".lean"])]
    receipt={"module":name,"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"cwd":str(p),"LEAN_PATH":env["LEAN_PATH"],"commands":[],"endpoints":endpoints}
    for stage,cmd in commands:
        start=time.time()
        cp=subprocess.run(cmd,cwd=p,env=env,capture_output=True,text=True,timeout=1200,preexec_fn=limited)
        text=cp.stdout+cp.stderr
        (logs/(stage+".log")).write_text(text)
        receipt["commands"].append({"stage":stage,"argv":cmd,"exit":cp.returncode,"seconds":time.time()-start})
        print(name,stage,cp.returncode,flush=True)
        if cp.returncode:
            print(text,flush=True);(logs/"receipt.json").write_text(json.dumps(receipt,indent=2));raise SystemExit(cp.returncode)
        if stage=="audit":
            used=set()
            for line in text.splitlines():
                if "depends on axioms:" in line:
                    used.update(x.strip() for x in line.rsplit("[",1)[1].split("]",1)[0].split(",") if x.strip())
            assert used<=set(["propext","Classical.choice","Quot.sound"]),(name,used)
            receipt["axioms"]=sorted(used)
    receipt["object_sha256"]=hashlib.sha256((p/(name+".olean")).read_bytes()).hexdigest()
    (logs/"receipt.json").write_text(json.dumps(receipt,indent=2))
    (hist/"latest.json").write_text(json.dumps(receipt,indent=2))

