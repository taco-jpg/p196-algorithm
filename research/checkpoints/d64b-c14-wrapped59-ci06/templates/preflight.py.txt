#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-c14-earlier-three-ci05"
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
 assert p["cache_count"]==132 and len(p["fresh_modules"])==2
 assert len(p["order"])==132+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 prior=json.loads((bundle/"cache_restoration_manifest.json").read_bytes())
 assert prior["status"]=="EXACT_EVIDENCE_PRESERVED" and same_pin(prior["input"],p["cache_restoration_input"])
 result=prior["result"]
 assert result["status"]=="KNOWN_SUCCESS_CACHE_RESTORATION_COMPLETE"
 assert result["completed_modules"]==128 and result["compiler_invocations"]==46 and result["cached_dependencies"]==82
 assert result["known_success_cache_reconstructions"]==46 and result["new_mathematical_sources"]==0 and result["new_mathematical_credit"]==0
 assert result["endpoint_audits"]==231 and result["original_Q_final_endpoints"]==66
 assert result["fresh_modules"]==p["restored_modules"] and len(p["restored_modules"])==46
 assert [r["module"] for r in result["results"]]==p["order"][:128]
 for known in result["results"]:
  module=known["module"]
  assert same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(known["output"],p["cached_objects"][module])
  if module in p["restored_modules"]:
   assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
   assert known["matches_prior_object"] is True and same_pin(known["prior_output"],p["cached_objects"][module])
   assert known["new_mathematical_credit"]==0
  else:
   assert known["source_compiler_invocations"]==0 and known["status"].startswith("REUSED_EXACT_")
 assert set(p["restored_modules"])<=set(p["order"][:128])
 restored_files=prior["object_files"]
 assert len(restored_files)==p["restoration_object_file_count"]==51
 assert {r["module"] for r in restored_files}==set(p["restored_modules"])
 for module in p["restored_modules"]:
  pieces=sorted((r for r in restored_files if r["module"]==module),key=lambda r:r["part"])
  assert [r["part"] for r in pieces]==list(range(1,len(pieces)+1))
  for row in pieces:
   assert row["parts"]==len(pieces) and row["audit_passed"] is True
   assert row["matches_prior_object"] is True and row["new_mathematical_credit"]==0
   assert same_pin(row["source"],p["sources"][module]["pin"])
   assert same_pin(row["object"],p["cached_objects"][module]) and same_pin(row["prior_object"],row["object"])
 assert p["new_mathematical_credit_for_reconstruction"]==0
 parent_raw=(bundle/"checked_parent_input.json").read_bytes();parent_input=json.loads(parent_raw)
 assert same_pin(identity(parent_raw),p["checked_parent_input"])
 assert parent_input["order"]==p["order"][:132] and parent_input["cache_count"]==131
 assert parent_input["fresh_modules"]==p["checked_parent_fresh_modules"]
 for module in parent_input["order"]:
  old_source=parent_input["sources"][module];current_source=p["sources"][module]
  assert same_pin(old_source["pin"],current_source["pin"])
  assert old_source["relative_path"]==current_source["relative_path"] and old_source["imports"]==current_source["imports"]
 for module,old_object in parent_input["cached_objects"].items():
  assert same_pin(old_object,p["cached_objects"][module])
 parent=json.loads((bundle/"checked_parent_outcome.json").read_bytes())
 assert parent["status"]=="ONE_NEW_SOURCE_LEAN0_SIX_CLEAN_AUDITS_THREE_ORIGINAL_Q_ENDPOINTS"
 assert parent["candidate"]==p["checked_baseline_commit"] and same_pin(parent["input"],p["checked_parent_input"])
 assert parent["compiler_invocations"]==1 and parent["dependency_rebuilds"]==0
 assert parent["new_axiom_audits"]==6 and parent["new_original_Q_endpoints"]==3
 assert parent["cached_objects_now"]==132 and parent["cache_packs_now"]==67
 assert [r["module"] for r in parent["results"]]==p["checked_parent_fresh_modules"]
 for known in parent["results"]:
  module=known["module"]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(known["output"],p["cached_objects"][module])
  assert same_pin(parent_input["sources"][module]["pin"],known["source"])
 retention=json.loads((bundle/"checked_parent_retention.json").read_bytes())
 assert retention["status"]=="PASS_ONE_NEW_OBJECT_FULLY_RETAINED"
 assert same_pin(retention["complete_records"],parent["records"]) and same_pin(retention["manifest"],parent["manifest"])
 assert retention["prior_objects"]==131 and retention["new_objects"]==1 and retention["total_objects"]==132
 assert retention["prior_packs"]==66 and retention["new_packs"]==1 and retention["total_packs"]==67
 assert [r["module"] for r in retention["files"]]==p["checked_parent_fresh_modules"]
 for item in retention["files"]:
  assert item["full_blob_available"] is True and item["part"]==item["parts"]==1
  assert same_pin(item["source"],p["sources"][item["module"]]["pin"])
  assert same_pin(item["object"],p["cached_objects"][item["module"]])
 failed_raw=(bundle/"failed_parent_outcome.json").read_bytes();exact(failed_raw,p["failed_parent_outcome"]);failed=json.loads(failed_raw)
 assert failed["status"]=="FIRST_SOURCE_LEAN1_THREE_SORRYAX_AUDITS_SECOND_SOURCE_UNATTEMPTED"
 assert failed["candidate"]==p["proposed_base"]["commit"] and failed["sole_parent"]==p["checked_baseline_commit"]
 assert failed["compiler_invocations"]==1 and failed["dependency_rebuilds"]==0
 assert failed["cached_objects_reused"]==132 and failed["cache_packs_reused"]==67 and failed["new_checked_objects"]==0
 assert failed["results"]["module"]==p["fresh_modules"][0] and failed["results"]["returncode"]==1
 assert failed["results"]["wall_timeout"] is False and failed["results"]["output"] is None
 assert same_pin(failed["results"]["source"],p["failed_first_source"])
 assert not same_pin(failed["results"]["source"],p["sources"][p["fresh_modules"][0]]["pin"])
 assert failed["second_source"]["module"]==p["fresh_modules"][1] and failed["second_source"]["status"]=="UNATTEMPTED_STRICT_STOP"
 assert same_pin(failed["second_source"]["source"],p["sources"][p["fresh_modules"][1]]["pin"])
 failed_retention_raw=(bundle/"failed_parent_retention.json").read_bytes();exact(failed_retention_raw,p["failed_parent_retention"])
 failed_retention=json.loads(failed_retention_raw)
 assert failed_retention["status"]=="COMPLETE_FAILED_RUN_EVIDENCE_RETAINED" and failed_retention["complete_records_full_blob_available"] is True
 assert same_pin(failed_retention["complete_records"],failed["records"]) and same_pin(failed_retention["complete_original_job_log"],failed["complete_job_log"])
 assert failed_retention["new_checked_objects"]==0 and failed_retention["second_source"]=="UNATTEMPTED"
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==132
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
 assert release["compiler_invocations"]==len(p["fresh_modules"]) and release["retries"]==0 and release["limits"]==p["limits"]
 peer_modules=[]
 for c in p["source_review_contracts"]:
  peer_raw=safe(bundle,c["file"]).read_bytes();exact(peer_raw,c["pin"]);peer=json.loads(peer_raw)
  assert peer["status"].startswith("PASS")
  assert same_pin(resolve(peer,c["source_selector"]),p["sources"][c["module"]]["pin"])
  peer_modules.append(c["module"])
 assert len(peer_modules)==2 and list(dict.fromkeys(peer_modules))==p["fresh_modules"]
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
 assert index["pack_count"]==p["cache_pack_count"]==67 and index["selected_object_count"]==132
 assert [r["module"] for r in index["objects"]]==p["order"][:132]
 assert len({r["module"] for r in index["objects"]})==132 and len({r["id"] for r in index["packs"]})==p["cache_pack_count"]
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
  if m in p["restored_modules"]:
   assert entry["Lean_returncode"]==0 and entry["audit_passed"] is True and entry["matches_prior_object"] is True
   assert same_pin(entry["prior_object"],row["object"]) and entry["new_mathematical_credit"]==0
  if m in p["checked_parent_fresh_modules"]:
   assert entry["Lean_returncode"]==0 and entry["audit_passed"] is True and entry["dependency_rebuild"] is False
   retained=next(x for x in retention["files"] if x["module"]==m)
   packrow=next(x for x in index["packs"] if x["id"]==row["pack_id"])
   assert same_pin(packrow["pin"],retained["pin"]) and same_pin(row["compressed_pin"],retained["compressed"])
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":132,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
