#!/usr/bin/env python3
"""Data-only materialization and ordered-PASS plan preparation; never invokes Lean."""
import argparse,hashlib,json,os,pathlib,re,stat,zipfile
P=pathlib.Path
ROOT=P("/workspace/shared/p196-root838-recovery549/remaining25")
SELECTION_GIT="66241d9da6db4a838bb6c8bc9cdd087be73e129f"
TEMPLATES_GIT="b2779a63260aa2c001948bdb4c65a3b20f84200a"
ALLOWED={"propext","Classical.choice","Quot.sound"}
def ident(b):
 return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
def checked_bytes(path,want):
 b=P(path).read_bytes();got=ident(b)
 for k in ("bytes","git_blob","sha256"):
  if k in want and got[k]!=want[k]: raise RuntimeError("Identity mismatch: "+str(path)+" "+k)
 return b
def exact_write(path,b):
 path=P(path)
 if path.exists():
  if path.is_symlink() or path.read_bytes()!=b: raise RuntimeError("Existing file differs: "+str(path))
  return "EXISTING_EXACT"
 with path.open("xb") as f:f.write(b)
 path.chmod(0o444)
 return "CREATED_EXACT"
def json_bytes(x):
 return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def load_frozen():
 if P(__file__).resolve().parent!=ROOT:raise RuntimeError("Unexpected preparation directory")
 inv=json.loads(checked_bytes(ROOT/"SELECTION.json",{"git_blob":SELECTION_GIT}))
 bundle=json.loads(checked_bytes(ROOT/"TEMPLATES.json",{"git_blob":TEMPLATES_GIT}))
 if len(inv["targets"])!=25 or len(bundle["plans"])!=25:raise RuntimeError("Selection count")
 checked_bytes(inv["driver"]["path"],inv["driver"]["identity"])
 ctx=json.loads(checked_bytes(inv["context"]["path"],inv["context"]["identity"]))
 mods=[p["module"] for p in ctx["providers"]]
 if mods!=inv["context"]["modules"] or len(mods)!=141:raise RuntimeError("Base context changed")
 if inv["excluded_accepted_target"]["module"] not in mods:raise RuntimeError("Excluded accepted target absent from base")
 seen=set(mods)|{"Lean","Std"}
 for i,(t,q) in enumerate(zip(inv["targets"],bundle["plans"])):
  if t["local_index"]!=i or q["index"]!=i or t["module"]!=q["module"]:raise RuntimeError("Target order")
  if t["module"] in seen or not set(t["imports"])<=seen:raise RuntimeError("Dependency order")
  seen.add(t["module"])
  p=json.loads(q["text"])
  if ident(q["text"].encode())!=q["identity"]:raise RuntimeError("Plan text identity")
  if p["module"]!=t["module"] or p["source"]["identity"]!=t["source"] or p["audit"]["identity"]!=t["audit"]:raise RuntimeError("Plan source/audit binding")
  if p["imports"]!=t["imports"] or p["endpoints"]!=t["axiom_endpoints"]:raise RuntimeError("Plan interface binding")
  expected=[{"module":a["module"],"receipt_path":inv["evidence_root"]+"/"+str(j)+"/RESULT.json","lib_path":inv["evidence_root"]+"/"+str(j)+"/lib"} for j,a in enumerate(inv["targets"][:i])]
  if p["accepted_new_modules"]!=expected:raise RuntimeError("Ordered receipt binding")
  if p["context_receipt"]!=inv["context"]["path"] or p["context_pin"]!=inv["context"]["identity"]:raise RuntimeError("Context binding")
  if p["source_commit"]!=inv["source_commit"] or p["runtime"]!=inv["runtime"]["pins"] or p["lean_root"]!=inv["runtime"]["lean_root"] or p["checker"]!=inv["runtime"]["checker"]:raise RuntimeError("Runtime/commit binding")
 return inv,bundle
def archive_member(z,name,want):
 pp=pathlib.PurePosixPath(name)
 if pp.is_absolute() or ".." in pp.parts or "\\" in name:raise RuntimeError("Unsafe member")
 infos=[i for i in z.infolist() if i.filename==name]
 if len(infos)!=1:raise RuntimeError("Missing/duplicate member: "+name)
 i=infos[0];mode=i.external_attr>>16
 if i.is_dir() or stat.S_ISLNK(mode) or stat.S_IFMT(mode) not in (0,stat.S_IFREG):raise RuntimeError("Nonregular member")
 if i.flag_bits&1:raise RuntimeError("Encrypted member")
 if i.file_size!=want["bytes"]:raise RuntimeError("Member length")
 with z.open(i) as f:b=f.read(i.file_size+1)
 if ident(b)!={k:want[k] for k in ("bytes","git_blob","sha256")}:raise RuntimeError("Member identity")
 return b
def materialize(inv,bundle):
 arc=inv["original_artifact"]
 if P(arc["path"]).stat().st_size!=arc["bytes"]:raise RuntimeError("Original archive length changed")
 rows=[]
 with zipfile.ZipFile(arc["path"]) as z:
  m=json.loads(archive_member(z,arc["manifest_member"],arc["manifest"]))
  if m["targets"]!=inv["original_remaining26_targets"]:raise RuntimeError("Original target inventory changed")
  for i,t in enumerate(inv["targets"]):
   old=m["targets"][i+1]
   if t["audit"]!=old["audit"] or (i and t["source"]!=old["source"]):raise RuntimeError("Unauthorized source/audit delta")
   for field in ("source","audit"):
    pin=t[field];dest=ROOT/"inputs"/(pin["git_blob"]+".lean")
    if i==0 and field=="source":
     b=checked_bytes(dest,pin);origin="SELECTED_GIT_REPAIR_ALREADY_MATERIALIZED"
    else:
     origin="frozen-cache/"+pin["git_blob"]+".txt";b=archive_member(z,origin,pin)
    status=exact_write(dest,b)
    if field=="source":
     imports=re.findall(r"^import\s+(\S+)",b.decode(),re.M)
     if imports!=t["imports"]:raise RuntimeError("Literal imports differ")
    rows.append({"index":i,"module":t["module"],"kind":field,"path":str(dest),"identity":ident(b),"origin":origin,"materialization":status})
 for q in bundle["plans"]:exact_write(q["template_path"],q["text"].encode())
 result={"schema":"p196.local-remaining25-materialization.v1","status":"EXACT_TEXTS_AND_TEMPLATES_READY","selection_git":SELECTION_GIT,"templates_git":TEMPLATES_GIT,"original_archive_previously_authenticated_by_root":True,"original_manifest":arc["manifest"],"rows":rows,"source_audit_files":len(rows),"templates":len(bundle["plans"]),"base_providers":141,"targets":25,"endpoints":54,"native":0,"provider_copy":0,"provider_decode":0,"provider_rebuild":0,"provider_replay":0,"archive_download":0}
 exact_write(ROOT/"MATERIALIZATION.json",json_bytes(result))
 return result
def validate_pass(inv,bundle,j):
 t=inv["targets"][j];q=bundle["plans"][j];expected=json.loads(q["text"]);out=P(q["output_path"]);rp=out/"RESULT.json"
 rb=rp.read_bytes();r=json.loads(rb)
 if r.get("status")!="PASS" or r.get("module")!=t["module"]:raise RuntimeError("Earlier target lacks exact PASS: "+str(j))
 if r.get("plan")!=q["identity"] or r.get("source_commit")!=inv["source_commit"] or r.get("new_module_attempt")!=expected["attempt"]:raise RuntimeError("Earlier plan/attempt mismatch")
 if r.get("context_receipt")!=inv["context"]["identity"]:raise RuntimeError("Earlier context mismatch")
 if r.get("accepted_provider_rebuilds")!=0 or r.get("accepted_provider_replays")!=0 or r.get("original_qualifications_retained") is not True:raise RuntimeError("Earlier custody mismatch")
 if json.loads((out/"PLAN.json").read_text())!=expected:raise RuntimeError("Written original plan differs")
 source=out/"src"/P(*t["module"].split(".")).with_suffix(".lean");audit=out/"Audit.lean"
 for kind,path in (("source",source),("audit",audit)):
  if r[kind]["path"]!=str(path) or r[kind]["identity"]!=t[kind]:raise RuntimeError("Earlier text binding")
  checked_bytes(path,t[kind])
 obj=out/"lib"/P(*t["module"].split(".")).with_suffix(".olean");oi=r.get("object",{})
 if oi.get("path")!=str(obj) or not obj.is_file():raise RuntimeError("Original object absent")
 op=oi.get("identity",{})
 if op.get("bytes",0)<=0 or obj.stat().st_size!=op["bytes"] or not re.fullmatch("[0-9a-f]{40}",op.get("git_blob","")) or not re.fullmatch("[0-9a-f]{64}",op.get("sha256","")):raise RuntimeError("Original object metadata invalid")
 stages=r.get("stages",[])
 names=["compile","official-replay","imported-full-audit"]
 if [s.get("stage") for s in stages]!=names:raise RuntimeError("Earlier gate sequence")
 lean=str(P(inv["runtime"]["lean_root"])/"bin"/"lean")
 commands=[
  [lean,"--trust=1","-j1","-DElab.async=false","-DwarningAsError=true","-o",str(obj),str(source.relative_to(out/"src"))],
  [inv["runtime"]["checker"],"--verbose",t["module"]],
  [lean,"--trust=1","-j1","-DElab.async=false","-DwarningAsError=true",str(audit)]
 ]
 for s,name,cmd in zip(stages,names,commands):
  if s.get("returncode")!=0 or s.get("timeout",False) or s.get("automatic_retry") is not False:raise RuntimeError("Earlier gate failed/retried")
  if s.get("command")!=cmd or s.get("cwd")!=str(out/"src"):raise RuntimeError("Earlier original command changed")
  if (s.get("cpu_limit_seconds"),s.get("wall_limit_seconds"),s.get("address_space_bytes"))!=(180,210,8589934592):raise RuntimeError("Earlier gate limits changed")
  lp=out/(name+".log")
  if s["log"]["path"]!=str(lp):raise RuntimeError("Original log path mismatch")
  checked_bytes(lp,s["log"]["identity"])
  if json.loads((out/(name+".json")).read_text())!=s:raise RuntimeError("Original stage record differs")
 ax=r.get("observed_axioms",{})
 if set(ax)!=set(t["axiom_endpoints"]) or any(not set(v)<=ALLOWED for v in ax.values()):raise RuntimeError("Earlier axiom inventory")
 return {"index":j,"module":t["module"],"receipt_path":str(rp),"receipt_identity":ident(rb),"object":oi,"stages":names,"object_bytes_rechecked_by_original_driver_at_next_entry":True}
def make_next(inv,bundle,index):
 if index<0 or index>=25:raise RuntimeError("Index outside selected scope")
 q=bundle["plans"][index];out=P(q["output_path"])
 if out.exists():raise RuntimeError("Target output already exists; no retry or replacement")
 prior=[validate_pass(inv,bundle,j) for j in range(index)]
 p=json.loads(q["text"]);checked_bytes(p["source"]["path"],p["source"]["identity"]);checked_bytes(p["audit"]["path"],p["audit"]["identity"])
 checked_bytes(q["template_path"],q["identity"])
 exact_write(q["plan_path"],q["text"].encode())
 receipt={"schema":"p196.local-remaining25-next-plan.v1","status":"READY_ROOT_ACTIVATION_REQUIRED","selection_git":SELECTION_GIT,"templates_git":TEMPLATES_GIT,"index":index,"module":q["module"],"plan":{"path":q["plan_path"],"identity":q["identity"]},"output":q["output_path"],"ordered_prior_pass_receipts":prior,"native":0,"provider_copy":0,"provider_decode":0,"driver_execution":0,"activation_authority":"Root838"}
 exact_write(ROOT/"plans"/("READY-"+str(index).zfill(3)+".json"),json_bytes(receipt))
 return receipt
def main():
 ap=argparse.ArgumentParser();ap.add_argument("action",choices=["materialize","next"]);ap.add_argument("--index",type=int);a=ap.parse_args()
 inv,bundle=load_frozen()
 if a.action=="materialize":r=materialize(inv,bundle);summary={k:r[k] for k in ("status","source_audit_files","templates","targets","endpoints","native")}
 else:
  if a.index is None:raise RuntimeError("--index is required")
  r=make_next(inv,bundle,a.index);summary={"status":r["status"],"index":r["index"],"plan":r["plan"],"prior_passes":len(r["ordered_prior_pass_receipts"]),"native":0}
 print(json.dumps(summary))
if __name__=="__main__":main()
