import base64,hashlib,json,pathlib,shutil,os
def pin(path):
 p=pathlib.Path(path); b=p.read_bytes()
 return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\\0"+b).hexdigest()}
def verify(path,expected):
 a=pin(path)
 for k in ("bytes","sha256","git_blob"):
  if k in expected and a[k]!=expected[k]: raise RuntimeError("Mismatch "+str(path)+" "+k)
 return a
def write_exact(path,data):
 p=pathlib.Path(path);p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f: f.write(data);f.flush();os.fsync(f.fileno())
 return pin(p)
def materialize(input_b64,runner_b64):
 input_bytes=base64.b64decode(input_b64,validate=True);runner_bytes=base64.b64decode(runner_b64,validate=True)
 d=json.loads(input_bytes);root=pathlib.Path(d["root"]);root.mkdir(exist_ok=False)
 files={}
 files["INPUT.json"]=write_exact(root/"INPUT.json",input_bytes)
 files["RUN.py"]=write_exact(root/"RUN.py",runner_bytes)
 rel=pathlib.Path(*d["module"].split("."))
 src=root/"sources"/rel.with_suffix(".lean");audit=root/"audit"/"ImportedAudit.lean"
 write_exact(src,d["source"].encode());write_exact(audit,d["audit"].encode())
 verify(src,d["sourcePin"]);verify(audit,d["auditPin"])
 copied=[]
 for row in d["closure"]["rows"]:
  for kind,origin in (("source","copy_source"),("object","copy_object")):
   verify(row[origin],row[kind])
   dest=pathlib.Path(row[kind]["path"]);dest.parent.mkdir(parents=True,exist_ok=True)
   if dest.exists(): raise RuntimeError("Existing destination "+str(dest))
   shutil.copyfile(row[origin],dest);verify(dest,row[kind])
  copied.append({"module":row["module"],"source":pin(row["source"]["path"]),"object":pin(row["object"]["path"]),"copy_source":row["copy_source"],"copy_object":row["copy_object"],"authority":row["authority"]})
 dep=next(x for x in copied if x["module"]==d["dependency"]["module"])
 il=d["accepted_F16_ilean"];verify(il["path"],il)
 dest=root/"objects"/pathlib.Path(*d["dependency"]["module"].split(".")).with_suffix(".ilean")
 shutil.copyfile(il["path"],dest);copied_ilean=verify(dest,il)
 m={"schema":"support388-H-native-materialization-v1","root":str(root),"holder":370,"operator":388,"source":pin(src),"audit":pin(audit),"dependency_source":dep["source"],"dependency_object":dep["object"],"accepted_closure":copied,"accepted_F16_ilean":copied_ilean,"accepted_authority":d["accepted_F16_result"],"provider_execution":0,"native_processes_created":0}
 files["MATERIALIZATION.json"]=write_exact(root/"MATERIALIZATION.json",(json.dumps(m,indent=2,ensure_ascii=False)+"\\n").encode())
 print(json.dumps({"status":"MATERIALIZED_NO_NATIVE","root":str(root),"files":files,"source":m["source"],"audit":m["audit"],"closure_modules":[x["module"] for x in copied],"holder":370,"operator":388},indent=2))
