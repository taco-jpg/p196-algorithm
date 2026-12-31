from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, re, shutil, subprocess, zipfile
def pb(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def pin(p):
 assert p.is_file() and not p.is_symlink(),str(p)
 return pb(p.read_bytes())
def save(p,o):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(o,indent=2,sort_keys=True)+"\n")
def safe(n):
 p=PurePosixPath(n);assert n and not p.is_absolute() and ".." not in p.parts and "." not in p.parts
 return p
def main():
 ap=argparse.ArgumentParser();ap.add_argument("mode",choices=["bind","copy"]);ap.add_argument("--root",required=True);a=ap.parse_args()
 root=Path(a.root).resolve();ctl=root/"controls";c=json.loads((ctl/"CONTROL.json").read_bytes());work=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
 for n,v in c["files"].items():assert Path(n).name==n and pin(ctl/n)==v,n
 if a.mode=="bind":
  ev=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes());an=c["packet_path"]+"/ACTIVATION.json";raw=(work/an).read_bytes();act=json.loads(raw)
  assert os.environ["GITHUB_REPOSITORY"]==c["repository"] and os.environ["GITHUB_REF"]=="refs/heads/"+c["branch"]
  assert os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
  assert ev["created"] is False and ev["deleted"] is False and ev["forced"] is False
  def git(*args):return subprocess.check_output(["git","-C",str(work),*args],timeout=60)
  head=os.environ["GITHUB_SHA"];parent=git("rev-parse","HEAD^").decode().strip()
  assert git("rev-parse","HEAD").decode().strip()==head and parent==act["preparation_commit"]==ev["before"]
  assert act["control"]==pin(ctl/"CONTROL.json") and act["workflow"]==pin(work/c["workflow_path"])
  assert act["case_ids"]==[x["id"] for x in c["cases"]] and act["branch"]==c["branch"]
  assert ev["head_commit"]["message"]==c["activation_message"] and git("show","-s","--format=%B","HEAD").decode().strip()==c["activation_message"]
  assert git("diff-tree","--no-commit-id","--name-only","-r","HEAD").decode().splitlines()==[an]
  out=root/"evidence/preentry";assert not (out/"ACTIVATION_BOUND.json").exists();out.mkdir(parents=True,exist_ok=True)
  for ref,name in [(head,"activation.commit"),(parent,"preparation.commit")]:
   b=git("cat-file","commit",ref);assert hashlib.sha1(b"commit "+str(len(b)).encode()+b"\0"+b).hexdigest()==ref;(out/name).write_bytes(b)
   if ref==parent:
    headers,message=b.split(b"\n\n",1)
    parents=[line.split(b" ",1)[1].decode() for line in headers.splitlines() if line.startswith(b"parent ")]
    assert parents==[c["preparation_parent"]] and message.decode().strip()==c["preparation_message"]
  (out/"ACTIVATION.json").write_bytes(raw)
  save(out/"ACTIVATION_BOUND.json",{"status":"EXACT_ACTIVATION_BOUND_NO_NATIVE_ENTRY","head":head,"parent":parent,"run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":1,"control":pin(ctl/"CONTROL.json"),"workflow":act["workflow"],"activation":pb(raw),"case_ids":act["case_ids"]})
  print(json.dumps({"status":"BOUND","head":head}),flush=True);return
 assert (root/"evidence/preentry/ACTIVATION_BOUND.json").is_file()
 rt=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162";runtime=json.loads((rt/"evidence/runtime.json").read_bytes())
 assert runtime["status"]=="PASSED" and runtime["toolchain"]=="leanprover/lean4:v4.19.0"
 for field,expected in [("compiler",c["runtime"]["lean_sha256"]),("checker",c["runtime"]["checker_sha256"])]:
  assert runtime[field]["sha256"]==expected and pin(Path(runtime[field]["path"]))["sha256"]==expected
 save(root/"evidence/RUNTIME_COPY_AUTHORITY.json",runtime)
 cat={"base89":[],"bridge39":[],"local_accepted_archive":[]};zs=[]
 for kind,folder in [("base89","root197-base89-download"),("bridge39","root197-bridge39-download")]:
  d=Path(os.environ["RUNNER_TEMP"])/folder;assert d.is_dir()
  for p in d.rglob("*"):
   assert not p.is_symlink()
   if p.is_file():cat[kind].append(("file",p,p.relative_to(d).as_posix(),p.stat().st_size))
 for row in c["archives"]:
  p=work/safe(row["path"]);assert pin(p)==row["pin"];z=zipfile.ZipFile(p);zs.append(z);seen=set()
  for i in z.infolist():
   safe(i.filename);assert i.filename not in seen;seen.add(i.filename)
   assert not i.is_dir() and ((i.external_attr>>16)&0o170000)!=0o120000
   cat["local_accepted_archive"].append(("zip",z,i.filename,i.file_size))
 if c.get("copy_import_original06") is not None:
  spec=c["copy_import_original06"];d=Path(os.environ["RUNNER_TEMP"])/spec["download_dir"];assert d.is_dir()
  for p in d.rglob("*"):assert not p.is_symlink()
  matches=[p for p in d.rglob("RESULT.json") if p.is_file() and p.stat().st_size==spec["original_result"]["bytes"] and pin(p)==spec["original_result"]]
  assert len(matches)==1 and matches[0].parent.name=="evidence"
  original_root=matches[0].parent.parent;original=json.loads(matches[0].read_bytes())
  assert original["status"]=="PASS_FROZEN_COMPACT_MATHEMATICS_BATCH"
  accepted=next(x for x in original["modules"] if x["module"]==spec["module"])
  assert accepted["status"]=="STRICT_REPLAY_FULL_TYPES_AXIOMS_PASS" and accepted["source"]==spec["source"] and accepted["object"]==spec["object"] and accepted["audit"]==spec["audit"]
  assert accepted["stage_intent_exists"] and accepted["stage_receipts_reconciled"]
  assert [x["stage"] for x in accepted["stages"]]==["strict-build","official-same-object-replay","imported-full-type-axiom-audit"]
  assert all(x["status"]=="PASS" and x["exit_code"]==0 and not x["wall_timeout"] for x in accepted["stages"])
  assert set(accepted["endpoint_axioms"])==set(json.loads((ctl/"ARBITRARY_RECOVERY.json").read_bytes())["recovered_provider"]["endpoints"])
  assert all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in accepted["endpoint_axioms"].values())
  registry=json.loads((ctl/"ARBITRARY_ORIGINAL_REGISTRY.json").read_bytes())
  assert next(x for x in registry["accepted_modules"] if x["module"]==spec["module"])==accepted
  recovery=json.loads((ctl/"ARBITRARY_RECOVERY.json").read_bytes())
  retained=[{"path":"evidence/RESULT.json","pin":spec["original_result"]}]
  retained += [{"path":sub+"/"+spec["module"]+ext,"pin":spec[key]} for sub,ext,key in [("sources",".lean","source"),("objects",".olean","object")]]
  retained += [{"path":"audits/CompactArbitraryCycleFullTypeAudit01.lean","pin":spec["audit"]}]
  retained += [{"path":x["path"],"pin":x["pin"]} for x in recovery["original_receipts"]+recovery["original_logs"]]
  for row in retained:
   p=original_root/safe(row["path"]);assert pin(p)==row["pin"]
   dest=root/"accepted-provider-imports"/safe(row["path"]);dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()
   dest.write_bytes(p.read_bytes());dest.chmod(0o444);assert pin(dest)==row["pin"]
   cat["local_accepted_archive"].append(("file",dest,row["path"],dest.stat().st_size))
  save(root/"evidence/ARBITRARY_ORIGINAL_COPY.json",{"status":"EXACT_ORIGINAL_ACCEPTED_PROVIDER_COPIED","module":spec["module"],"source":spec["source"],"object":spec["object"],"original_result":spec["original_result"],"artifact":spec["artifact"],"original_case_root":str(original_root),"retained":retained,"provider_compile_calls":0,"provider_replay_calls":0})
 def find(kind,rel,want):
  for typ,obj,name,size in cat[kind]:
   if size!=want["bytes"] or not (name==rel or name.endswith("/"+rel)):continue
   b=obj.read_bytes() if typ=="file" else obj.read(name)
   if pb(b)==want:return b,{"kind":kind,"member":name,"pin":want}
  raise RuntimeError("Exact accepted input missing: "+kind+"/"+rel)
 authority=json.loads((ctl/"BASE89_AUTHORITY.json").read_bytes())
 assert authority["status"]=="EXACT_ORIGINAL_BYTES_RESTORED_NO_NATIVE_ENTRY" and len(authority["providers"])==authority["provider_count"]==89
 b,_=find("base89","RESULT.json",c["base_original_result"])
 out=root/"evidence/provider_originals";out.mkdir(parents=True,exist_ok=True);(out/"BASE_ORIGINAL_RESULT.json").write_bytes(b)
 restored=[];seen=set()
 for row in c["providers"]:
  m=row["module"];assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*",m) and m not in seen;seen.add(m)
  r={"module":m,"source":row["source"],"object":row["object"],"origin":row["origin"],"copies":[]}
  for sub,ext,key in [("sources",".lean","source"),("objects",".olean","object")]:
   rel=m.replace(".","/")+ext;b,where=find(row["origin"],rel,row[key]);dest=root/"providers"/sub/rel
   dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();dest.write_bytes(b);dest.chmod(0o444);assert pin(dest)==row[key];r["copies"].append(where)
  if row["origin"]=="base89":
   original=next(x for x in authority["providers"] if x["module"]==m);assert original["source"]==row["source"] and original["object"]==row["object"]
  else:
   rp=ctl/row["receipt_file"];receipt=json.loads(rp.read_bytes())
   if m=="CompactArbitraryCycle":
    assert receipt["status"]=="PASS_FROZEN_COMPACT_MATHEMATICS_BATCH"
    accepted=next(x for x in receipt["modules"] if x["module"]==m)
    assert accepted["status"]=="STRICT_REPLAY_FULL_TYPES_AXIOMS_PASS" and accepted["source"]==row["source"] and accepted["object"]==row["object"]
    assert accepted["stage_intent_exists"] and accepted["stage_receipts_reconciled"] and len(accepted["stages"])==3
    assert all(x["status"]=="PASS" and x["exit_code"]==0 for x in accepted["stages"])
    assert all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in accepted["endpoint_axioms"].values())
   else:
    assert receipt["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT" and receipt["module"]==m and receipt["object"]==row["object"] and receipt["source"]==row["source"]
   r["acceptance_receipt"]=pin(rp)
  restored.append(r)
 assert len(restored)==135
 for x in c["cases"]:
  case=root/"cases"/x["id"];assert re.fullmatch(r"[a-z0-9-]+",x["id"]) and not case.exists()
  for sub in ("sources","audits","objects","evidence"):(case/sub).mkdir(parents=True,exist_ok=True)
  for sub,field,key in [("sources","source_file","source"),("audits","audit_file","audit")]:
   src=ctl/x[field];assert pin(src)==x[key];s=src.read_text();assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b",s) and "skipKernel" not in s and "debug." not in s
   dest=case/sub/src.name;shutil.copyfile(src,dest);dest.chmod(0o444)
  save(case/"CASE.json",x)
 for z in zs:z.close()
 save(root/"evidence/PROVIDERS_RESTORED.json",{"status":"EXACT_ACCEPTED_OBJECT_COPY_ONLY","providers":restored,"provider_count":135,"provider_compile_calls":0,"provider_replay_calls":0,"base_original_result":c["base_original_result"],"archives":c["archives"],"artifacts":c["artifacts"]})
 print(json.dumps({"status":"EXACT_ACCEPTED_OBJECT_COPY_ONLY","providers":135,"cases":len(c["cases"])}),flush=True)
if __name__=="__main__":main()
