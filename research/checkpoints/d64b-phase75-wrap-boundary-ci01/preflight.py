#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-phase75-wrap-boundary-ci01"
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
 assert p["cache_count"]==99 and len(p["fresh_modules"])==5
 assert len(p["order"])==99+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 # Select99 successful objects from the exact accepted126-object authority.
 prior_raw=(bundle/"history/same_four_ci04/ci_input.json").read_bytes();prior_input=json.loads(prior_raw)
 prior_index_raw=(bundle/"history/same_four_ci04/cache_pack_index.json").read_bytes();prior_index=json.loads(prior_index_raw)
 before_index_raw=(bundle/"history/same_four_ci04/prior_cache_pack_index.json").read_bytes();before_index=json.loads(before_index_raw)
 prior_out_raw=(bundle/"history/same_four_ci04/actual_outcome.json").read_bytes();prior_out=json.loads(prior_out_raw)
 prior_ret_raw=(bundle/"history/same_four_ci04/actual_retention.json").read_bytes();prior_ret=json.loads(prior_ret_raw)
 prior_actual_raw=(bundle/"history/same_four_ci04/actual_binding.json").read_bytes();prior_actual=json.loads(prior_actual_raw)
 prior_peer_raw=(bundle/"history/same_four_ci04/runtime_peer.json").read_bytes();prior_peer=json.loads(prior_peer_raw)
 authority=p["parent_actual_authority"]
 for label,data in (("input",prior_raw),("cache_index",prior_index_raw),("prior_cache_index",before_index_raw),("outcome",prior_out_raw),("retention",prior_ret_raw),("actual_binding",prior_actual_raw),("runtime_peer",prior_peer_raw)):
  exact(data,authority[label])
 assert prior_out["status"]=="KERNEL_ACCEPTED_FOUR_FRESH_SOURCES"
 assert prior_ret["status"]=="RETAIN_126_OBJECTS_69_PACKS_NO_REPLAY"
 assert prior_actual["status"]=="PASS_KERNEL_ACCEPTED_FOUR" and prior_actual["checks_passed"]==328 and prior_actual["checks_failed"]==[]
 assert prior_peer["status"].startswith("PASS") and prior_peer["checks_passed"]==6952 and prior_peer["checks_failed"]==[]
 assert prior_out["candidate"]==prior_ret["candidate"]==p["proposed_base"]["commit"]
 assert prior_out["tree"]==prior_ret["tree"]==p["proposed_base"]["tree"]
 assert prior_out["run_id"]==prior_ret["run_id"]==52179075666 and prior_out["job_id"]==prior_ret["job_id"]==161351952582
 assert same_pin(prior_out["input"],identity(prior_raw)) and same_pin(prior_ret["input"],identity(prior_raw)) and same_pin(prior_peer["input"],identity(prior_raw))
 assert same_pin(prior_ret["outcome"],identity(prior_out_raw)) and same_pin(prior_out["runtime_peer"],identity(prior_peer_raw))
 assert same_pin(prior_out["actual_binding"],identity(prior_actual_raw)) and same_pin(prior_ret["actual_binding"],identity(prior_actual_raw))
 assert same_pin(prior_ret["current_cache_index"],identity(prior_index_raw)) and same_pin(prior_ret["prior_index"],identity(before_index_raw))
 assert same_pin(prior_input["controls"]["cache_pack_index.json"],identity(before_index_raw))
 assert prior_out["compiler_invocations"]==4 and prior_out["dependency_rebuilds"]==prior_out["retries"]==0
 assert prior_out["cache_objects_before"]==prior_ret["prior_objects"]==122 and prior_out["cache_packs_before"]==prior_ret["prior_packs"]==64
 assert prior_out["cache_objects_after"]==prior_ret["new_cache_objects"]==prior_actual["total_objects"]==126
 assert prior_out["cache_packs_after"]==prior_ret["new_cache_packs"]==prior_actual["total_packs"]==69
 assert prior_out["accepted_audits"]==prior_ret["accepted_audits"]==prior_actual["accepted_audits"]==8
 assert prior_out["conditional_original_Q_endpoints"]==prior_ret["conditional_Q_endpoints"]==prior_actual["conditional_Q_endpoints"]==3
 assert prior_ret["all_prior_objects_preserved_without_rebuild"] is True and prior_ret["object_compiler_replays"]==0
 assert len(prior_input["order"])==126 and prior_input["cache_count"]==len(prior_input["cached_objects"])==122
 assert before_index["selected_object_count"]==len(before_index["objects"])==122 and before_index["pack_count"]==len(before_index["packs"])==64
 assert prior_index["selected_object_count"]==len(prior_index["objects"])==126 and prior_index["pack_count"]==len(prior_index["packs"])==69
 assert prior_index["objects"][:122]==before_index["objects"] and prior_index["packs"][:64]==before_index["packs"]
 assert [r["module"] for r in prior_index["objects"]]==prior_input["order"]
 prior_rows={r["module"]:r for r in prior_index["objects"]}
 for module in prior_input["order"]:
  assert same_pin(prior_rows[module]["source"],prior_input["sources"][module]["pin"])
  if module in prior_input["cached_objects"]:assert same_pin(prior_rows[module]["object"],prior_input["cached_objects"][module])
 accepted=prior_out["successful_results"]
 assert accepted==prior_ret["accepted_source_results"]==prior_actual["accepted"] and len(accepted)==4
 assert [r["module"] for r in accepted]==prior_input["fresh_modules"]
 assert prior_ret["new_objects"]==prior_actual["new_objects"]==4 and prior_ret["new_containers"]==prior_actual["new_containers"]==5
 assert len(prior_ret["new_object_containers"])==5
 for row in accepted:
  module=row["module"]
  assert row["returncode"]==0 and row["wall_timeout"] is False and row["error"] is None and row["output"] is not None
  assert same_pin(row["source"],prior_input["sources"][module]["pin"]) and same_pin(row["output"],prior_rows[module]["object"])
  containers=[x for x in prior_ret["new_object_containers"] if x["module"]==module]
  assert len(containers)==containers[0]["parts"]
  for part in containers:
   assert same_pin(part["source"],row["source"]) and same_pin(part["object"],row["output"])
   assert part["audit_passed"] is True and part["dependency_rebuild"] is False
 assert p["global_retained_cache"]=={"objects":126,"packs":69,"authority":authority["retention"],"cache_index":authority["cache_index"]}
 assert p["order"][:99]==[m for m in prior_input["order"] if m in p["cached_objects"]]
 assert set(p["cached_objects"])==set(p["order"][:99])
 for module in p["order"][:99]:
  assert same_pin(p["sources"][module]["pin"],prior_input["sources"][module]["pin"])
  assert p["sources"][module]["imports"]==prior_input["sources"][module]["imports"] and p["sources"][module]["relative_path"]==prior_input["sources"][module]["relative_path"]
  expected_kind=prior_input["sources"][module]["kind"] if module in prior_input["cached_objects"] else prior_rows[module]["source_kind"]
  assert p["sources"][module]["kind"]==expected_kind
  assert same_pin(p["cached_objects"][module],prior_rows[module]["object"])
 for kind in {p["sources"][m]["kind"] for m in p["cached_objects"]}:
  if kind=="checked_same_four_ci04_dependency":
   assert p["cache_authority"][kind]=={"outcome":authority["outcome"],"retention":authority["retention"],"actual_binding":authority["actual_binding"],"checks":328,"canonical_acceptance":False}
  else:assert p["cache_authority"][kind]==prior_input["cache_authority"][kind]
 assert all(m not in prior_input["sources"] for m in p["fresh_modules"])
 assert p["fresh_modules"]==["P196.N228ClosingPrefix85.Phase37SixEightWrapReturn","P196.N228ClosingPrefix85.Phase75ThreeTailReturn","P196.N228ClosingPrefix85.Phase75TailLapCycle","P196.N228ClosingPrefix85.Phase75TailTerminalSources","P196.N228ClosingPrefix85.Phase75TailBoundarySources"]
 assert p["sources"][p["fresh_modules"][0]]["imports"]==["P196.N228ClosingPrefix85.Phase37SixEightPortReturn"]
 for number,module in enumerate(p["fresh_modules"][1:],1):assert p["sources"][module]["imports"]==[p["fresh_modules"][number-1]]
 assert p["module_original_Q_counts"]=={m:1 for m in p["fresh_modules"]}
 assert p["audit_count"]==20 and p["completion_marker_count"]==5 and p["original_Q_endpoint_count"]==5
 assert p["endpoint_categories"]=={"conditional_history_endpoints":3,"generic_First228_interfaces":7,"other_generic_audits":10,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==99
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
 selected=json.loads((bundle/"selected_source_closure.json").read_bytes())
 assert p["selected_source_count"]==104 and p["selected_checked_parents"]==99
 assert selected["order"]==p["selected_modules"]==[m for m in p["order"] if m not in p["cache_only_modules"]]
 assert len(selected["sources"])==104 and set(selected["sources"])==set(selected["order"])
 assert selected["counts"]=={"sources":104,"accepted_dependencies":73,"locally_checked_dependencies":26,"new_uncompiled":5}
 assert len(p["cache_only_modules"])==0
 assert all(m in p["cached_objects"] and m not in p["fresh_modules"] for m in p["cache_only_modules"])
 assert all(m in p["selected_modules"] for m in p["fresh_modules"])
 for module in selected["order"]:
  assert same_pin(selected["sources"][module]["pin"],p["sources"][module]["pin"])
  assert selected["sources"][module]["imports"]==p["sources"][module]["imports"]
  # All unselected historical sources remain in the exact predecessor branch and records.
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==p["fresh_modules"] and release["new_sources"]=={m:p["sources"][m]["pin"] for m in p["fresh_modules"]}
 assert release["compiler_invocations"]==len(p["fresh_modules"]) and release["retries"]==0 and release["limits"]==p["limits"]
 assert p["source_peer_pending"] is False
 peer_modules=[]
 for c in p["source_review_contracts"]:
  peer_raw=safe(bundle,c["file"]).read_bytes();exact(peer_raw,c["pin"]);peer=json.loads(peer_raw)
  assert peer["status"].startswith("PASS")
  assert same_pin(resolve(peer,c["source_selector"]),p["sources"][c["module"]]["pin"])
  peer_modules.append(c["module"])
 assert peer_modules==p["fresh_modules"]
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
 assert index["pack_count"]==29 and index["selected_object_count"]==99
 assert len(index["packs"])==29 and len(index["objects"])==99
 assert [r["module"] for r in index["objects"]]==p["order"][:99]
 assert len({r["module"] for r in index["objects"]})==99 and len({r["id"] for r in index["packs"]})==29
 assert same_pin(index["prior_index"],identity(prior_index_raw))
 assert index["objects"]==[r for r in prior_index["objects"] if r["module"] in p["cached_objects"]]
 used_pack_ids={r["pack_id"] for r in index["objects"]}
 used_pack_ids.update(part["pack_id"] for row in index["objects"] for part in row.get("data_parts",[]))
 assert index["packs"]==[r for r in prior_index["packs"] if r["id"] in used_pack_ids]
 assert all(p["sources"][r["module"]]["kind"]==(prior_input["sources"][r["module"]]["kind"] if r["module"] in prior_input["cached_objects"] else r["source_kind"]) for r in index["objects"])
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
  assert entry["encoding"]==row["encoding"] in ("gzip-mtime0-base64","gzip+base64","gzip-base64")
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":99,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
