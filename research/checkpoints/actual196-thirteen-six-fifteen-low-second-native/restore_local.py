import hashlib,json,os,subprocess
from pathlib import Path
R=Path(__file__).parent
plan=json.loads((R/"LOCAL_PLAN_CURRENT.json").read_text())
root=Path(plan["isolated_root"])
root.mkdir(parents=True,exist_ok=True)
receipts=[]
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def checked(b,p,label):
 h=pin(b)
 for k in ("bytes","sha256","git_blob"):
  if p.get(k) is not None and h[k]!=p[k]:raise RuntimeError("identity mismatch "+label+" "+k)
 return h
def gitread(p):
 return subprocess.check_output(["git","-C",plan["repo_read_only"],"show",p.get("origin_commit",p.get("commit"))+":"+p.get("origin_path",p.get("path"))],stderr=subprocess.PIPE)
for p in plan["providers"]:
 for role,suffix in (("source",".lean"),("object",".olean")):
  expect=p[role]
  if p["module"]=="P196.Foundations.LychrelDigitSums":
   origin=plan["foundation_cache"][role];b=Path(origin).read_bytes()
  else:
   origin=expect["origin_commit"]+":"+expect["origin_path"];b=gitread(expect)
  h=checked(b,expect,p["module"]+" "+role)
  path=root/(p["module"].replace(".","/")+suffix)
  if path.exists() and path.read_bytes()!=b:raise RuntimeError("existing target differs "+str(path))
  path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
  receipts.append({"kind":"accepted_import_only","module":p["module"],"role":role,"origin":origin,"local_path":str(path),**h})
for role,suffix in (("source",".lean"),("audit",None)):
 p=plan["target"][role];b=gitread(p);h=checked(b,p,role)
 path=root/(plan["target"]["module"].replace(".","/")+suffix) if suffix else root/"ImportedAudit.lean"
 path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
 receipts.append({"kind":"new_uncompiled_target","role":role,"origin":p["commit"]+":"+p["path"],"local_path":str(path),**h})
inv=gitread(plan["target"]["inventory"]);(root/"TYPE_INVENTORY.json").write_bytes(inv)
checker=Path(plan["checker"]);csha=hashlib.sha256(checker.read_bytes()).hexdigest()
if csha!=plan["expected_checker_sha256"]:raise RuntimeError("checker mismatch")
version=subprocess.check_output([plan["toolchain"],"--version"],text=True).strip()
if "4.19.0" not in version or "6caaee842e94" not in version:raise RuntimeError("toolchain mismatch")
out={"schema":"p196-root95-local-three-provider-restoration-v1","status":"PREPARED_NO_NATIVE_TARGET_INVOCATION","toolchain_version":version,"checker_sha256":csha,"provider_count":3,"accepted_recompiles":0,"accepted_replays":0,"original_endpoint_requests":0,"artifact_requests":0,"current2_included":False,"files":receipts}
(root/"RESTORATION_RECEIPT.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"providers":3,"new_module":plan["target"]["module"],"files":len(receipts),"bytes":sum(r["bytes"] for r in receipts),"checker":csha}))
