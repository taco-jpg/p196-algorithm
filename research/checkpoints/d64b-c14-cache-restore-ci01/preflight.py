#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-c14-cache-restore-ci01"
FIELDS=("bytes","sha256","git_blob")
def identity(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def exact(b,p):
 q=identity(b)
 assert all(q[k]==p[k] for k in FIELDS),("identity mismatch",q,p)
 return q
def put(path,obj):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("x",encoding="utf-8") as f:
  json.dump(obj,f,ensure_ascii=False,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
def safe(root,relative):
 r=Path(relative)
 assert not r.is_absolute() and ".." not in r.parts,relative
 p=(root/r).resolve();p.relative_to(root.resolve())
 return p
def resolve(value,selector):
 for key in selector:value=value[key]
 return value
def module_path(module,suffix):
 assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module),module
 return module.replace(".","/")+suffix
def same_pin(a,b):
 return all(a[k]==b[k] for k in FIELDS)
def prepare(bundle,work,compiler,meta):
 bundle=bundle.resolve();work=work.resolve();compiler=compiler.resolve()
 assert not work.exists(),"work directory already exists"
 raw=(bundle/"ci_input.json").read_bytes();p=json.loads(raw)
 assert p["schema"]=="d64b-portable-reviewed-chain-ci-input-v1" and p["case_id"]==CASE
 assert platform.system()=="Linux" and platform.machine() in ("x86_64","AMD64")
 assert meta["event"]=="push" and meta["repository"]==p["repository"]
 assert meta["ref"]=="refs/heads/"+p["branch"] and meta["run_attempt"]=="1"
 assert re.fullmatch(r"[0-9a-f]{40}",meta["commit"])
 repo=bundle.parents[2]
 assert bundle==repo/p["archive_path"]
 actual=subprocess.run(["git","rev-parse","HEAD"],cwd=repo,env={"PATH":"/usr/bin:/bin"},stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout.decode().strip()
 assert actual==meta["commit"],"checkout commit mismatch"
 assert p["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"threads":1}
 assert p["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
 assert p["cache_count"]==82 and len(p["fresh_modules"])==46
 assert len(p["order"])==128 and len(set(p["order"]))==128
 assert set(p["cached_objects"]).isdisjoint(p["fresh_modules"])
 assert set(p["cached_objects"])|set(p["fresh_modules"])==set(p["order"])
 assert p["fresh_modules"]==[m for m in p["order"] if m not in p["cached_objects"]]
 assert p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":46,"dependency_rebuilds":46,"retries":0}
 assert p["reconstruction_modules"]==p["fresh_modules"] and p["new_math_modules"]==[]
 assert p["new_mathematical_credit_for_reconstruction"]==0
 assert set(p["prior_outputs"])==set(p["reconstruction_modules"])
 prior=json.loads((bundle/"prior_success_records.json").read_bytes())
 assert prior["status"]=="ALL_46_EXACT_SOURCES_PREVIOUSLY_SUCCESSFUL"
 assert prior["source_order"]==p["reconstruction_modules"] and set(prior["records"])==set(p["reconstruction_modules"])
 for module in p["reconstruction_modules"]:
  known=prior["records"][module];saved=known["evidence"]
  assert known["status"]=="KNOWN_SUCCESS_OBJECT_BYTES_MISSING" and known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][module]["pin"]) and same_pin(known["expected_object"],p["prior_outputs"][module])
  if saved["raw"] is not None:
   exact(saved["raw"]["body"].encode(),saved["raw"]["pin"]);old=json.loads(saved["raw"]["body"])
  else:
   assert module=="P196.N228ClosingPrefix85.Phase45No843910"
   old=saved["raw_aggregate"]["value"]
  assert old["module"]==module and old["returncode"]==0 and old["wall_timeout"] is False and old["error"] is None
  assert same_pin(old["source"],p["sources"][module]["pin"]) and same_pin(old["output"],p["prior_outputs"][module])
  text=saved["log"]["body"];exact(text.encode(),saved["log"]["pin"]);assert same_pin(old["log"],saved["log"]["pin"])
  found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
  free=re.findall(r"'([^']+)' does not depend on any axioms",text)
  audits=[{"name":n,"axioms":[x.strip() for x in a.split(",") if x.strip()]} for n,a in found]+[{"name":n,"axioms":[]} for n in free]
  assert "sorryAx" not in text and all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in audits)
  assert len(audits)==len(p["module_audits"][module]) and {x["name"] for x in audits}==set(p["module_audits"][module])
  assert all(marker in text for marker in p["module_markers"][module])
  for field in ("audit","dispatch"):
   if saved[field] is not None:exact(saved[field]["body"].encode(),saved[field]["pin"])
  if saved["audit"] is not None:assert json.loads(saved["audit"]["body"])["passed"] is True
  assert known["original_source_path"]==p["original_source_paths"][module]["path"]
  assert known["original_source_root"]==p["original_source_paths"][module]["root"]
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==82
 assert expected["order"]==p["order"] and expected["fresh_modules"]==p["fresh_modules"]
 assert expected["limits"]==p["limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"])
 assert expected["total_audits"]==p["audit_count"] and expected["original_Q_targets"]==p["original_Q_endpoint_count"]
 for m in p["order"]:
  assert same_pin(expected["sources"][m]["pin"],p["sources"][m]["pin"])
  assert expected["sources"][m]["path"]==p["sources"][m]["relative_path"]
  assert expected["sources"][m]["imports"]==p["sources"][m]["imports"]
 for row in expected["cache"]:
  assert same_pin(row["source"],p["sources"][row["module"]]["pin"])
  assert same_pin(row["object"],p["cached_objects"][row["module"]])
 for m in p["fresh_modules"]:
  assert expected["module_audits"][m]["names"]==p["module_audits"][m]
  assert expected["module_audits"][m]["markers"]==p["module_markers"][m]
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==p["fresh_modules"] and release["new_sources"]=={m:p["sources"][m]["pin"] for m in p["fresh_modules"]}
 assert release["compiler_invocations"]==46 and release["retries"]==0 and release["limits"]==p["limits"]
 assert release["reconstruction_modules"]==p["fresh_modules"] and release["new_math_modules"]==[]
 assert release["prior_outputs"]==p["prior_outputs"] and release["new_mathematical_credit"]==0
 assert release["preserve_original_source_paths"] is True
 assert p["source_review_contracts"]==[],"No new mathematical source is selected"
 assert expected["prior_outputs"]==p["prior_outputs"] and expected["original_source_paths"]==p["original_source_paths"]
 source_rows=json.loads((bundle/"sources.json").read_bytes())["sources"]
 assert set(source_rows)==set(p["order"])
 source_bytes={};positions={m:i for i,m in enumerate(p["order"])}
 for m in p["order"]:
  row=p["sources"][m];b=source_rows[m]["body"].encode()
  exact(b,row["pin"]);assert same_pin(source_rows[m]["pin"],row["pin"])
  assert row["relative_path"]==module_path(m,".lean")
  imports=[v for s in re.findall(r"^import ([^\n]+)$",b.decode(),re.M) for v in s.split()]
  assert imports==row["imports"],("imports",m)
  for dep in imports:
   if dep.startswith("P196."):assert dep in positions and positions[dep]<positions[m],("dependency order",m,dep)
   else:assert dep in ("Std","Init","Lean.Elab.Tactic.Omega"),("external import",dep)
  source_bytes[m]=b
 index=json.loads((bundle/"cache_pack_index.json").read_bytes())
 assert index["pack_count"]==12 and index["selected_object_count"]==82
 assert [r["module"] for r in index["objects"]]==[m for m in p["order"] if m in p["cached_objects"]]
 assert len({r["module"] for r in index["objects"]})==82 and len({r["id"] for r in index["packs"]})==12
 pack_data={};pack_observations=[]
 for row in index["packs"]:
  b=safe(bundle,row["file"]).read_bytes();q=exact(b,row["pin"])
  pack_data[row["id"]]=json.loads(b);pack_observations.append({"id":row["id"],"file":row["file"],"pin":q})
 for row in index["objects"]:
  m=row["module"]
  assert same_pin(row["source"],p["sources"][m]["pin"]) and same_pin(row["object"],p["cached_objects"][m])
  entry=resolve(pack_data[row["pack_id"]],row["selector"])
  if row["entry_has_module"]:assert entry["module"]==m
  else:assert row["selector"][-1]==m
  assert same_pin(entry[row["object_pin_field"]],row["object"])
  if "source" in entry:assert same_pin(entry["source"],row["source"])
  assert entry[row.get("encoding_field","encoding")]==row["encoding"] in ("gzip-mtime0-base64","gzip+base64","gzip-base64")
  if "data_parts" in row:
   assert len(row["data_parts"])==entry["parts"]
   for number,part in enumerate(row["data_parts"],1):
    item=resolve(pack_data[part["pack_id"]],part["selector"])
    assert item["module"]==m and item["part"]==number and item["parts"]==len(row["data_parts"])
    assert same_pin(item["source"],row["source"]) and same_pin(item["object"],row["object"])
    assert same_pin(item["compressed"],row["compressed_pin"]) and item["encoding"]==row["encoding"]
    assert item["Lean_returncode"]==0 and item["audit_passed"] is True
 assert shutil.disk_usage(work.parent).free>1000000000
 work.mkdir();(work/"sources").mkdir();(work/"restored_cache").mkdir()
 for m,b in source_bytes.items():
  out=safe(work/"sources",p["sources"][m]["relative_path"]);out.parent.mkdir(parents=True,exist_ok=True)
  with out.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
 aliases=[]
 for root in sorted({x["root"] for x in p["original_source_paths"].values()}):
  target=Path(root)
  assert target.is_absolute() and ".." not in target.parts
  assert root.startswith("/workspace/library-files/.scratch-d64b-") or root.startswith("/workspace/scratch/d64b-root-recovery3-20261223/")
  assert not target.exists() and not target.is_symlink(),("historical source alias already exists",root)
  target.parent.mkdir(parents=True,exist_ok=True)
  target.symlink_to(work/"sources",target_is_directory=True)
  assert target.resolve()==(work/"sources").resolve()
  aliases.append({"historical_root":root,"target":str(work/"sources")})
 for module,row in p["original_source_paths"].items():
  assert row["path"]==row["root"]+"/"+module_path(module,".lean")
  exact(Path(row["path"]).read_bytes(),p["sources"][module]["pin"])
 cache={}
 with (work/"cache_restoration.jsonl").open("x",encoding="utf-8") as log:
  for row in index["objects"]:
   entry=resolve(pack_data[row["pack_id"]],row["selector"])
   encoded=("".join(resolve(pack_data[x["pack_id"]],x["selector"])[x["data_field"]] for x in row["data_parts"]) if "data_parts" in row else entry[row["data_field"]])
   compressed=base64.b64decode(encoded,validate=True)
   if row["compressed_pin"] is not None:exact(compressed,row["compressed_pin"])
   with gzip.GzipFile(fileobj=io.BytesIO(compressed),mode="rb") as g:
    b=g.read(row["object"]["bytes"]+1)
    assert len(b)==row["object"]["bytes"] and g.read(1)==b"",("decompressed length",row["module"])
   q=exact(b,row["object"]);path=safe(work/"restored_cache",module_path(row["module"],".olean"));path.parent.mkdir(parents=True,exist_ok=True)
   with path.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
   cache[row["module"]]={"path":str(path),"pin":q}
   log.write(json.dumps({"module":row["module"],"source":row["source"],"object":q,"pack_id":row["pack_id"],"selector":row["selector"],"compiler_invocations":0})+"\n");log.flush();os.fsync(log.fileno())
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":82,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":46,"historical_source_aliases":aliases,"new_mathematical_credit":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
