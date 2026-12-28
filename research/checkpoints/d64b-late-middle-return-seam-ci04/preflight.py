#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-late-middle-return-seam-ci04"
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
 assert p["cache_count"]==106 and len(p["fresh_modules"])==2
 assert len(p["order"])==106+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 # Keep all historical checks scoped to the exact consumed CI03 input.
 current_ci04_p=p
 ci03_raw=(bundle/"history/late_ci03/ci_input.json").read_bytes()
 exact(ci03_raw,p["prior_ci03_authority"]["input"]);ci03_input=json.loads(ci03_raw)
 assert ci03_input["cache_count"]==105 and len(ci03_input["fresh_modules"])==3
 p=ci03_input
 # Keep all historical checks scoped to the exact consumed CI02 input.
 current_ci03_p=p
 ci02_raw=(bundle/"history/late_ci02/ci_input.json").read_bytes();exact(ci02_raw,p["prior_ci02_authority"]["input"]);ci02_input=json.loads(ci02_raw)
 assert ci02_input["case_id"]=="d64b-late-middle-return-seam-ci02" and ci02_input["cache_count"]==104 and len(ci02_input["fresh_modules"])==4
 p=ci02_input
 # Run the unchanged Boundary validator against its exact successful input.
 current_ci02_p=p
 ci01_raw=(bundle/"history/late_ci01/ci_input.json").read_bytes();exact(ci01_raw,p["prior_ci01_authority"]["input"]);ci01_input=json.loads(ci01_raw)
 assert ci01_input["case_id"]=="d64b-late-middle-return-seam-ci01" and len(ci01_input["fresh_modules"])==4
 p=ci01_input
 late_p=p
 boundary_input_raw=(bundle/"history/boundary_ci03/ci_input.json").read_bytes()
 exact(boundary_input_raw,p["boundary_ci03_authority"]["input"])
 boundary_input=json.loads(boundary_input_raw)
 assert boundary_input["case_id"]=="d64b-phase75-wrap-boundary-ci03"
 assert boundary_input["cache_count"]==103 and len(boundary_input["fresh_modules"])==1
 p=boundary_input
 # Bind the exact consumed CI02 input before validating its inherited cache ancestry.
 current_p=p
 terminal_input_raw=(bundle/"history/terminal_ci02/ci_input.json").read_bytes()
 exact(terminal_input_raw,p["terminal_ci02_authority"]["input"])
 terminal_input=json.loads(terminal_input_raw)
 assert terminal_input["case_id"]=="d64b-phase75-wrap-boundary-ci02"
 assert terminal_input["cache_count"]==102 and len(terminal_input["fresh_modules"])==2
 p=terminal_input
 # Preserve the exact99-object selection from the accepted126-object baseline.
 prior_raw=(bundle/"history/same_four_ci04/ci_input.json").read_bytes();prior_input=json.loads(prior_raw)
 prior_index_raw=(bundle/"history/same_four_ci04/cache_pack_index.json").read_bytes();prior_index=json.loads(prior_index_raw)
 before_index_raw=(bundle/"history/same_four_ci04/prior_cache_pack_index.json").read_bytes();before_index=json.loads(before_index_raw)
 prior_out_raw=(bundle/"history/same_four_ci04/actual_outcome.json").read_bytes();prior_out=json.loads(prior_out_raw)
 prior_ret_raw=(bundle/"history/same_four_ci04/actual_retention.json").read_bytes();prior_ret=json.loads(prior_ret_raw)
 prior_actual_raw=(bundle/"history/same_four_ci04/actual_binding.json").read_bytes();prior_actual=json.loads(prior_actual_raw)
 prior_peer_raw=(bundle/"history/same_four_ci04/runtime_peer.json").read_bytes();prior_peer=json.loads(prior_peer_raw)
 authority=p["baseline_actual_authority"]
 for label,data in (("input",prior_raw),("cache_index",prior_index_raw),("prior_cache_index",before_index_raw),("outcome",prior_out_raw),("retention",prior_ret_raw),("actual_binding",prior_actual_raw),("runtime_peer",prior_peer_raw)):
  exact(data,authority[label])
 assert prior_out["status"]=="KERNEL_ACCEPTED_FOUR_FRESH_SOURCES"
 assert prior_ret["status"]=="RETAIN_126_OBJECTS_69_PACKS_NO_REPLAY"
 assert prior_actual["status"]=="PASS_KERNEL_ACCEPTED_FOUR" and prior_actual["checks_passed"]==328 and prior_actual["checks_failed"]==[]
 assert prior_peer["status"].startswith("PASS") and prior_peer["checks_passed"]==6952 and prior_peer["checks_failed"]==[]
 assert prior_out["candidate"]==prior_ret["candidate"]==p["baseline_actual_candidate"]["commit"]
 assert prior_out["tree"]==prior_ret["tree"]==p["baseline_actual_candidate"]["tree"]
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
 assert p["baseline_retained_cache"]=={"objects":126,"packs":69,"authority":authority["retention"],"cache_index":authority["cache_index"]}
 assert p["order"][:99]==[m for m in prior_input["order"] if m in p["cached_objects"]]
 assert set(p["cached_objects"])==set(p["order"][:102])
 for module in p["order"][:99]:
  assert same_pin(p["sources"][module]["pin"],prior_input["sources"][module]["pin"])
  assert p["sources"][module]["imports"]==prior_input["sources"][module]["imports"] and p["sources"][module]["relative_path"]==prior_input["sources"][module]["relative_path"]
  expected_kind=prior_input["sources"][module]["kind"] if module in prior_input["cached_objects"] else prior_rows[module]["source_kind"]
  assert p["sources"][module]["kind"]==expected_kind
  assert same_pin(p["cached_objects"][module],prior_rows[module]["object"])
 for kind in {p["sources"][m]["kind"] for m in p["order"][:99]}:
  if kind=="checked_same_four_ci04_dependency":
   assert p["cache_authority"][kind]=={"outcome":authority["outcome"],"retention":authority["retention"],"actual_binding":authority["actual_binding"],"checks":328,"canonical_acceptance":False}
  else:assert p["cache_authority"][kind]==prior_input["cache_authority"][kind]
 # Bind the consumed partial First5 result; only its three successful rows become cache.
 first5_input_raw=(bundle/"history/first5_ci01/ci_input.json").read_bytes();first5_input=json.loads(first5_input_raw)
 first5_index_raw=(bundle/"history/first5_ci01/cache_pack_index.json").read_bytes();first5_index=json.loads(first5_index_raw)
 first5_out_raw=(bundle/"history/first5_ci01/actual_outcome.json").read_bytes();first5_out=json.loads(first5_out_raw)
 first5_binding_raw=(bundle/"history/first5_ci01/actual_binding.json").read_bytes();first5_binding=json.loads(first5_binding_raw)
 first5_append_raw=(bundle/"history/first5_ci01/cache_append.json").read_bytes();first5_append=json.loads(first5_append_raw)
 first5_ret_raw=(bundle/"history/first5_ci01/actual_retention.json").read_bytes();first5_ret=json.loads(first5_ret_raw)
 current_authority=p["parent_actual_authority"]
 for label,data in (("input",first5_input_raw),("selected_cache_index",first5_index_raw),("outcome",first5_out_raw),("actual_binding",first5_binding_raw),("cache_append",first5_append_raw),("retention",first5_ret_raw)):
  exact(data,current_authority[label])
 assert first5_out["status"]=="PARTIAL_SUCCESS_THREE_ACCEPTED_ONE_FAILED_ONE_UNATTEMPTED"
 assert first5_binding["status"]=="PASS_ACTUAL_PARTIAL_SUCCESS_AND_ADDITIVE_CACHE"
 assert first5_ret["status"]=="SAVED_EVIDENCE_AND_OPAQUE_PACK_IDENTITIES_BOUND"
 assert first5_ret["candidate"]==first5_out["candidate"] and first5_ret["tree"]==first5_out["tree"]
 assert first5_ret["run_id"]==first5_out["run_id"] and first5_ret["job_id"]==first5_out["job_id"]
 assert first5_ret["evidence"]==first5_out["evidence"]
 assert same_pin(first5_ret["actual_binding"],identity(first5_binding_raw))
 assert len(first5_ret["opaque_successful_object_files"])==3
 assert first5_out["checks_passed"]==first5_binding["checks_passed"]==1270 and first5_out["checks_failed"]==first5_binding["checks_failed"]==[]
 assert first5_out["candidate"]==first5_binding["candidate"]==p["proposed_base"]["commit"]
 assert first5_out["tree"]==first5_binding["tree"]==p["proposed_base"]["tree"]
 assert first5_out["run_id"]==first5_binding["run_id"]==52190517003 and first5_out["job_id"]==first5_binding["job_id"]==161388893576
 assert first5_out["terminal_conclusion"]=="failure" and first5_out["compiler_invocations"]==4 and first5_out["planned_invocations"]==5
 assert first5_out["cached_objects_reused"]==99 and first5_out["selected_source_inventory"]==104 and first5_out["selected_input_packs"]==29
 assert first5_out["no_dependency_rebuild"] is True and first5_out["no_query_or_solver"] is True
 assert first5_out["resource_limits"]==p["limits"] and first5_out["canonical_acceptance"] is False
 assert same_pin(first5_out["actual_binding"],identity(first5_binding_raw))
 assert same_pin(first5_out["retention"],current_authority["retention"])
 assert first5_out["evidence"]==first5_binding["evidence"]
 assert same_pin(first5_out["evidence"]["input"],identity(first5_input_raw))
 assert same_pin(first5_input["controls"]["cache_pack_index.json"],identity(first5_index_raw))
 assert first5_input["parent_actual_authority"]==p["baseline_actual_authority"]
 assert first5_input["proposed_base"]==p["baseline_actual_candidate"] and first5_input["global_retained_cache"]==p["baseline_retained_cache"]
 assert first5_input["order"]==p["order"] and first5_input["cache_count"]==len(first5_input["cached_objects"])==99
 assert first5_index["selected_object_count"]==len(first5_index["objects"])==99 and first5_index["pack_count"]==len(first5_index["packs"])==29
 assert first5_index["objects"]==[r for r in prior_index["objects"] if r["module"] in first5_input["cached_objects"]]
 old_pack_ids={r["pack_id"] for r in first5_index["objects"]}
 old_pack_ids.update(q["pack_id"] for r in first5_index["objects"] for q in r.get("data_parts",[]))
 assert first5_index["packs"]==[r for r in prior_index["packs"] if r["id"] in old_pack_ids]
 assert first5_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:99]}
 accepted_names=first5_out["successful_sources"]
 assert accepted_names==first5_input["fresh_modules"][:3]==p["order"][99:102]
 assert first5_out["accepted_new_sources"]==first5_out["new_objects"]==first5_out["new_packs"]==3
 assert first5_out["new_clean_audits"]==10 and first5_out["successful_conditional_original_Q_endpoints"]==3
 assert len(first5_out["successful_source_results"])==len(first5_binding["accepted"])==3
 assert first5_out["successful_audits"]==[name for m in accepted_names for name in first5_input["module_audits"][m]]
 assert first5_out["successful_markers"]==[name for m in accepted_names for name in first5_input["module_markers"][m]]
 assert first5_append["prior_scope"]=={"objects":128,"packs":71} and first5_append["current_scope"]=={"objects":131,"packs":74}
 assert same_pin(first5_append["prior_main_cache"],first5_out["cache_before"]["index"])
 assert same_pin(first5_append["current_main_cache"],first5_out["cache_after"]["index"])
 assert same_pin(first5_binding["additive_cache131"],first5_out["cache_after"]["index"])
 assert len(first5_append["object_rows"])==len(first5_append["pack_rows"])==3
 assert [r["module"] for r in first5_append["object_rows"]]==accepted_names
 for number,row in enumerate(first5_out["successful_source_results"]):
  module=row["module"];object_row=first5_append["object_rows"][number];pack_row=first5_append["pack_rows"][number];observed=first5_binding["accepted"][number]
  assert module==accepted_names[number]==observed["module"]
  assert row["returncode"]==0 and row["wall_timeout"] is False and row["error"] is None and row["object"] is not None
  assert same_pin(row["source"],first5_input["sources"][module]["pin"]) and same_pin(row["source"],object_row["source"]) and same_pin(row["source"],observed["source"])
  assert same_pin(row["object"],object_row["object"]) and same_pin(row["object"],observed["object"]) and same_pin(row["object"],p["cached_objects"][module])
  assert same_pin(row["opaque_pack"],pack_row["pin"]) and same_pin(row["compressed"],object_row["compressed_pin"])
  assert row["audit_names"]==first5_input["module_audits"][module]==observed["audit_names"] and row["clean_audits"]==len(row["audit_names"])
  assert [row["marker"]]==first5_input["module_markers"][module] and row["marker"]==observed["marker"]
  assert object_row["pack_id"]==pack_row["id"]==72+number and object_row["file"]==pack_row["file"]=="packs/cache_"+str(72+number)+".json"
  assert object_row["selector"]==[] and object_row["object_pin_field"]=="object" and object_row["entry_has_module"] is True
  assert object_row["encoding"]=="gzip-mtime0-base64" and object_row["data_field"]=="data"
  assert object_row["data_parts"]==[{"pack_id":pack_row["id"],"selector":[],"data_field":"data"}]
  retained=first5_ret["opaque_successful_object_files"][number]
  assert retained["module"]==module and retained["part"]==retained["parts"]==1
  assert retained["audit_passed"] is True and retained["dependency_rebuild"] is False
  assert same_pin(retained["source"],row["source"]) and same_pin(retained["object"],row["object"]) and same_pin(retained["compressed"],row["compressed"])
  assert same_pin(retained["record"]["pin"],pack_row["pin"]) and len(retained["record"]["parts"])==1 and same_pin(retained["record"]["parts"][0],pack_row["pin"])
  stem="records/run/"+str(100+number)+"_"+module
  raw_entry=first5_ret["complete_fresh_records"][stem+"_raw_result.json"];audit_entry=first5_ret["complete_fresh_records"][stem+"_audit.json"]
  exact(raw_entry["body"].encode(),raw_entry["pin"]);exact(audit_entry["body"].encode(),audit_entry["pin"])
  assert same_pin(raw_entry["pin"],row["raw_result"]) and same_pin(audit_entry["pin"],row["audit"])
  actual_raw=json.loads(raw_entry["body"]);actual_audit=json.loads(audit_entry["body"])
  assert actual_raw["module"]==actual_audit["module"]==module and actual_raw["returncode"]==0 and actual_raw["wall_timeout"] is False and actual_raw["error"] is None
  assert same_pin(actual_raw["source"],row["source"]) and same_pin(actual_raw["output"],row["object"])
  assert actual_audit["passed"] is True and [q["name"] for q in actual_audit["audits"]]==row["audit_names"] and actual_audit["expected_markers"]==[row["marker"]]
  assert all(set(q["axioms"])<=set(p["allowed_axioms"]) and "sorryAx" not in q["axioms"] for q in actual_audit["audits"])
  assert p["sources"][module]["kind"]==object_row["source_kind"]=="checked_first5_ci01_dependency"
  assert p["sources"][module]["imports"]==first5_input["sources"][module]["imports"] and p["sources"][module]["relative_path"]==first5_input["sources"][module]["relative_path"]
  assert same_pin(p["sources"][module]["pin"],row["source"])
 assert p["cache_authority"]["checked_first5_ci01_dependency"]=={"outcome":current_authority["outcome"],"retention":current_authority["retention"],"actual_binding":current_authority["actual_binding"],"cache_append":current_authority["cache_append"],"checks":1270,"canonical_acceptance":False}
 assert p["global_retained_cache"]=={"objects":131,"packs":74,"authority":current_authority["retention"],"cache_index":first5_append["current_main_cache"]}
 assert p["fresh_modules"]==first5_input["fresh_modules"][3:]==["P196.N228ClosingPrefix85.Phase75TailTerminalSources","P196.N228ClosingPrefix85.Phase75TailBoundarySources"]
 assert first5_out["failed_source"]["module"]==p["fresh_modules"][0] and first5_out["failed_source"]["returncode"]==1 and first5_out["failed_source"]["object"] is None
 assert same_pin(first5_out["failed_source"]["source"],first5_input["sources"][p["fresh_modules"][0]]["pin"])
 assert first5_out["unattempted_sources"]==first5_binding["unattempted"] and len(first5_out["unattempted_sources"])==1
 assert first5_out["unattempted_sources"][0]["module"]==p["fresh_modules"][1] and first5_out["unattempted_sources"][0]["status"]=="UNATTEMPTED"
 assert same_pin(first5_out["unattempted_sources"][0]["source"],p["sources"][p["fresh_modules"][1]]["pin"])
 assert p["sources"][p["fresh_modules"][1]]==first5_input["sources"][p["fresh_modules"][1]]
 assert p["sources"][p["fresh_modules"][0]]["imports"]==["P196.N228ClosingPrefix85.Phase75TailLapCycle"]
 assert p["sources"][p["fresh_modules"][1]]["imports"]==[p["fresh_modules"][0]]
 assert p["module_original_Q_counts"]=={m:1 for m in p["fresh_modules"]}
 assert p["audit_count"]==10 and p["completion_marker_count"]==2 and p["original_Q_endpoint_count"]==2
 assert p["endpoint_categories"]=={"conditional_history_endpoints":0,"generic_First228_interfaces":2,"other_generic_audits":8,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 # Restore the current one-fresh scope after the unchanged historical validator.
 p=current_p
 terminal_authority=p["terminal_ci02_authority"]
 terminal_index_raw=(bundle/"history/terminal_ci02/cache_pack_index.json").read_bytes();terminal_index=json.loads(terminal_index_raw)
 terminal_out_raw=(bundle/"history/terminal_ci02/actual_outcome.json").read_bytes();terminal_out=json.loads(terminal_out_raw)
 terminal_ret_raw=(bundle/"history/terminal_ci02/actual_retention.json").read_bytes();terminal_ret=json.loads(terminal_ret_raw)
 terminal_binding_raw=(bundle/"history/terminal_ci02/actual_binding.json").read_bytes();terminal_binding=json.loads(terminal_binding_raw)
 terminal_append_raw=(bundle/"history/terminal_ci02/cache_append.json").read_bytes();terminal_append=json.loads(terminal_append_raw)
 terminal_peer_raw=(bundle/"history/terminal_ci02/runtime_peer.json").read_bytes();terminal_peer=json.loads(terminal_peer_raw)
 for label,data in (("input",terminal_input_raw),("selected_cache_index",terminal_index_raw),("outcome",terminal_out_raw),("retention",terminal_ret_raw),("actual_binding",terminal_binding_raw),("cache_append",terminal_append_raw),("runtime_peer",terminal_peer_raw)):
  exact(data,terminal_authority[label])
 assert terminal_out["status"]=="ONE_ACCEPTED_ONE_FAILED"
 assert terminal_ret["status"]=="PRESERVE_ONE_NEW_ACCEPTED_OBJECT_AND_ALL_PRIOR_CACHE"
 assert terminal_binding["status"]=="PASS_ONE_ACCEPTED_ONE_REJECTED" and terminal_binding["checks_passed"]==415 and terminal_binding["checks_failed"]==[]
 assert terminal_peer["status"].startswith("PASS") and terminal_peer["checks_passed"]==3468 and terminal_peer["checks_failed"]==[]
 assert terminal_out["candidate"]==terminal_binding["candidate"]==p["proposed_base"]["commit"]=="67ce7b271d60ef65968c0aa3bd81206d9720301a"
 assert terminal_out["tree"]==p["proposed_base"]["tree"]=="9af0c27d3c0a98d0f0054640907ba2193af6d2e4"
 assert terminal_out["run_id"]==terminal_binding["run_id"]==52199059745 and terminal_out["job_id"]==terminal_binding["job_id"]==161416357607
 assert same_pin(terminal_out["input"],identity(terminal_input_raw)) and same_pin(terminal_peer["input"],identity(terminal_input_raw))
 assert same_pin(terminal_out["actual_binding"],identity(terminal_binding_raw)) and same_pin(terminal_ret["actual_binding"],identity(terminal_binding_raw))
 assert same_pin(terminal_ret["outcome"],identity(terminal_out_raw)) and same_pin(terminal_out["peer"],identity(terminal_peer_raw))
 assert terminal_out["fresh_compiler_invocations"]==terminal_binding["compiler_invocations"]==2
 assert terminal_out["accepted_dependency_compiler_invocations"]==terminal_binding["accepted_dependency_compiler_invocations"]==0
 assert terminal_out["cached_dependencies_reused"]==len(terminal_input["cached_objects"])==102
 assert terminal_ret["retained_selected_count"]==102 and terminal_ret["new_selected_count"]==103 and terminal_ret["new_selected_pack_count"]==33
 assert terminal_ret["retained_global_count"]==131 and terminal_ret["new_global_count"]==132 and terminal_ret["new_global_pack_count"]==75
 assert terminal_out["accepted_audits"]==5 and terminal_out["accepted_markers"]==1 and terminal_out["generic_First228_interfaces"]==1
 assert terminal_out["cycle_constructions"]==terminal_out["actual196_entries"]==0 and terminal_out["unattempted"]==[]
 assert len(terminal_out["accepted"])==len(terminal_binding["accepted"])==len(terminal_append["objects"])==len(terminal_ret["new_objects"])==1
 assert len(terminal_out["failed"])==len(terminal_binding["failed"])==1
 assert terminal_append["objects"]==terminal_ret["new_objects"] and terminal_append["packs"]==terminal_ret["new_packs"] and len(terminal_append["packs"])==1
 assert same_pin(terminal_append["prior_selected_index"],identity(terminal_index_raw))
 assert same_pin(terminal_append["actual_binding"],identity(terminal_binding_raw)) and same_pin(terminal_append["outcome"],identity(terminal_out_raw)) and same_pin(terminal_append["retention"],identity(terminal_ret_raw))
 assert same_pin(terminal_ret["prior_selected_index"],identity(terminal_index_raw))
 assert same_pin(terminal_input["controls"]["cache_pack_index.json"],identity(terminal_index_raw))
 terminal_module,boundary_module=terminal_input["fresh_modules"]
 assert terminal_module=="P196.N228ClosingPrefix85.Phase75TailTerminalSources"
 assert boundary_module=="P196.N228ClosingPrefix85.Phase75TailBoundarySources"
 accepted_terminal=terminal_out["accepted"][0];terminal_row=terminal_append["objects"][0]
 assert accepted_terminal["module"]==terminal_row["module"]==terminal_module
 assert accepted_terminal["raw"]==terminal_binding["accepted"][0]["raw"] and accepted_terminal["audit"]==terminal_binding["accepted"][0]["audit"]
 assert accepted_terminal["raw"]["returncode"]==0 and accepted_terminal["raw"]["wall_timeout"] is False and accepted_terminal["raw"]["error"] is None
 assert accepted_terminal["audit"]["passed"] is True and len(accepted_terminal["audit"]["audits"])==5
 assert [a["name"] for a in accepted_terminal["audit"]["audits"]]==terminal_input["module_audits"][terminal_module]
 assert accepted_terminal["audit"]["expected_markers"]==terminal_input["module_markers"][terminal_module]
 assert all(set(a["axioms"])<=set(p["allowed_axioms"]) and "sorryAx" not in a["axioms"] for a in accepted_terminal["audit"]["audits"])
 assert same_pin(accepted_terminal["raw"]["source"],terminal_row["source"]) and same_pin(terminal_row["source"],terminal_input["sources"][terminal_module]["pin"])
 assert same_pin(accepted_terminal["raw"]["output"],terminal_row["object"]) and same_pin(accepted_terminal["object"],terminal_row["object"])
 assert same_pin(accepted_terminal["compressed"],terminal_row["compressed_pin"]) and same_pin(accepted_terminal["opaque_pack"],terminal_append["packs"][0]["pin"])
 failed_boundary=terminal_out["failed"][0]
 assert failed_boundary["module"]==boundary_module and failed_boundary["raw"]==terminal_binding["failed"][0]["raw"]
 assert failed_boundary["raw"]["returncode"]==1 and failed_boundary["raw"]["output"] is None and failed_boundary["audit"]["passed"] is False
 assert same_pin(failed_boundary["raw"]["source"],terminal_input["sources"][boundary_module]["pin"])
 assert terminal_ret["failed_sources"][0]["module"]==boundary_module and terminal_ret["failed_sources"][0]["output"] is None
 assert p["parent_actual_authority"]==terminal_authority
 assert p["order"]==terminal_input["order"] and p["fresh_modules"]==[boundary_module]
 assert set(p["cached_objects"])==set(p["order"][:103]) and p["cache_count"]==103
 for module in terminal_input["cached_objects"]:
  assert p["cached_objects"][module]==terminal_input["cached_objects"][module] and p["sources"][module]==terminal_input["sources"][module]
 assert p["cached_objects"][terminal_module]==terminal_row["object"]
 terminal_source=p["sources"][terminal_module];old_terminal_source=terminal_input["sources"][terminal_module]
 assert terminal_source==dict(old_terminal_source,kind="checked_terminal_boundary_ci02_dependency")
 assert terminal_row["source_kind"]=="checked_terminal_boundary_ci02_dependency"
 assert p["cache_authority"]["checked_terminal_boundary_ci02_dependency"]=={"outcome":terminal_authority["outcome"],"retention":terminal_authority["retention"],"actual_binding":terminal_authority["actual_binding"],"cache_append":terminal_authority["cache_append"],"checks":415,"canonical_acceptance":False}
 assert p["sources"][boundary_module]["imports"]==[terminal_module] and p["sources"][boundary_module]["relative_path"]==terminal_input["sources"][boundary_module]["relative_path"]
 assert p["sources"][boundary_module]["pin"]!=terminal_input["sources"][boundary_module]["pin"]
 assert p["module_audits"]=={boundary_module:terminal_input["module_audits"][boundary_module]}
 assert p["module_markers"]=={boundary_module:terminal_input["module_markers"][boundary_module]}
 assert p["module_original_Q_counts"]=={boundary_module:1}
 assert p["audit_count"]==5 and p["completion_marker_count"]==1 and p["original_Q_endpoint_count"]==1
 assert p["endpoint_categories"]=={"conditional_history_endpoints":0,"generic_First228_interfaces":1,"other_generic_audits":4,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 assert p["global_retained_cache"]=={"objects":132,"packs":75,"authority":terminal_authority["retention"],"cache_index":terminal_authority["global_after"]}
 # Restore the four-fresh scope and bind the actual accepted Boundary append.
 p=late_p
 boundary_authority=p["boundary_ci03_authority"]
 boundary_index_raw=(bundle/"history/boundary_ci03/cache_pack_index.json").read_bytes();boundary_index=json.loads(boundary_index_raw)
 boundary_out_raw=(bundle/"history/boundary_ci03/actual_outcome.json").read_bytes();boundary_out=json.loads(boundary_out_raw)
 boundary_ret_raw=(bundle/"history/boundary_ci03/actual_retention.json").read_bytes();boundary_ret=json.loads(boundary_ret_raw)
 boundary_binding_raw=(bundle/"history/boundary_ci03/actual_binding.json").read_bytes();boundary_binding=json.loads(boundary_binding_raw)
 boundary_append_raw=(bundle/"history/boundary_ci03/cache_append.json").read_bytes();boundary_append=json.loads(boundary_append_raw)
 boundary_peer_raw=(bundle/"history/boundary_ci03/runtime_peer.json").read_bytes();boundary_peer=json.loads(boundary_peer_raw)
 boundary_packet_raw=(bundle/"history/boundary_ci03/runtime_packet.json").read_bytes()
 for label,data in (("input",boundary_input_raw),("selected_cache_index",boundary_index_raw),("outcome",boundary_out_raw),("retention",boundary_ret_raw),("actual_binding",boundary_binding_raw),("cache_append",boundary_append_raw),("runtime_peer",boundary_peer_raw),("runtime_packet",boundary_packet_raw)):
  exact(data,boundary_authority[label])
 assert boundary_out["status"]=="BOUNDARY_ACCEPTED_ALL103_PARENTS_REUSED"
 assert boundary_ret["status"]=="KEEP_ALL103_PRIOR_OBJECTS_APPEND_ACCEPTED_BOUNDARY"
 assert boundary_binding["status"]=="PASS_ACCEPT_BOUNDARY_RETAIN_103" and boundary_binding["checks_passed"]==321 and boundary_binding["checks_failed"]==[]
 assert boundary_peer["status"].startswith("PASS") and boundary_peer["checks_passed"]==3596 and boundary_peer["checks_failed"]==[]
 assert boundary_out["candidate"]==p["proposed_base"]["commit"]=="db3a514b979b2a22995fd6983c9e14e40b9e6b03"
 assert boundary_out["tree"]==p["proposed_base"]["tree"]=="cd60bcb2f2f924c79d55d9da8d6a8fd7f2a5c9b5"
 assert boundary_out["run_id"]==52205554549 and boundary_out["job_id"]==161437112190 and boundary_out["run_attempt"]==1
 assert same_pin(boundary_out["input"],identity(boundary_input_raw)) and same_pin(boundary_peer["input"],identity(boundary_input_raw))
 assert same_pin(boundary_out["runtime_packet"],identity(boundary_packet_raw)) and same_pin(boundary_out["runtime_peer"],identity(boundary_peer_raw))
 assert same_pin(boundary_out["actual_binding"],identity(boundary_binding_raw)) and same_pin(boundary_ret["actual_binding"],identity(boundary_binding_raw))
 assert same_pin(boundary_ret["outcome"],identity(boundary_out_raw)) and same_pin(boundary_ret["cache_append"],identity(boundary_append_raw))
 assert boundary_out["kernel_accepted"] is True and boundary_out["canonical_acceptance"] is False
 assert boundary_out["compiler_invocations"]==boundary_binding["compiler_invocations"]==1
 assert boundary_out["dependency_rebuilds"]==boundary_out["queries"]==boundary_out["retries"]==0
 assert boundary_out["original_consumed"] is True and boundary_ret["original_consumed"] is True
 assert boundary_out["original_replay_authorized"] is False and boundary_ret["original_replay_authorized"] is False
 assert boundary_out["envelope_fetched"] is False and boundary_out["opaque_packs_fetched"] is False
 assert boundary_ret["accepted_source_recompile_authorized"] is False and boundary_ret["old_prefixes_exact"] is True
 assert boundary_binding["retained_cache_objects"]==103 and boundary_binding["retained_cache_packs"]==33
 assert boundary_ret["selected_objects"]==104 and boundary_ret["selected_packs"]==34
 assert boundary_ret["global_objects"]==133 and boundary_ret["global_packs"]==76
 assert same_pin(boundary_ret["selected_after"],boundary_authority["selected_after"]) and same_pin(boundary_ret["global_after"],boundary_authority["global_after"])
 assert same_pin(boundary_append["actual_outcome"],identity(boundary_out_raw)) and same_pin(boundary_append["actual_binding"],identity(boundary_binding_raw))
 assert same_pin(boundary_append["prior_selected"],identity(boundary_index_raw))
 assert same_pin(boundary_input["controls"]["cache_pack_index.json"],identity(boundary_index_raw))
 assert boundary_append["new_selected_counts"]=={"objects":104,"packs":34} and boundary_append["new_global_counts"]=={"objects":133,"packs":76}
 assert boundary_append["old_objects_unchanged"] is True and boundary_append["old_packs_unchanged"] is True
 assert boundary_index["selected_object_count"]==103 and boundary_index["pack_count"]==33
 assert boundary_index["objects"]==terminal_index["objects"]+terminal_append["objects"]
 assert boundary_index["packs"]==terminal_index["packs"]+terminal_append["packs"]
 boundary_row=boundary_append["object"];boundary_pack=boundary_append["pack"]
 assert boundary_row["module"]==boundary_out["module"]==boundary_ret["accepted_module"]==boundary_binding["accepted_module"]==boundary_module
 assert boundary_input["fresh_modules"]==[boundary_module]
 for pin in (boundary_out["source"],boundary_ret["source"],boundary_binding["source"],boundary_input["sources"][boundary_module]["pin"]):
  assert same_pin(pin,boundary_row["source"])
 for pin in (boundary_out["object"],boundary_ret["object"],boundary_binding["object"]):
  assert same_pin(pin,boundary_row["object"])
 assert same_pin(boundary_out["opaque_pack"],boundary_pack["pin"]) and same_pin(boundary_ret["opaque_pack"],boundary_pack["pin"])
 assert same_pin(boundary_out["compressed"],boundary_row["compressed_pin"])
 assert boundary_pack["id"]==boundary_row["pack_id"]==76 and boundary_pack["file"]==boundary_row["file"]=="packs/cache_76.json"
 assert boundary_row["selector"]==[] and boundary_row["data_parts"]==[{"pack_id":76,"selector":[],"data_field":"data"}]
 assert boundary_row["source_kind"]=="checked_boundary_ci03_dependency"
 boundary_result=boundary_out["compiler_result"]
 assert boundary_result["module"]==boundary_module and boundary_result["returncode"]==0 and boundary_result["wall_timeout"] is False and boundary_result["error"] is None
 assert same_pin(boundary_result["source"],boundary_row["source"]) and same_pin(boundary_result["output"],boundary_row["object"])
 assert boundary_out["clean_audits"]==boundary_binding["clean_audits"]==5 and boundary_out["original_Q_interfaces"]==boundary_binding["original_Q_interfaces"]==1
 assert boundary_out["audit_names"]==boundary_input["module_audits"][boundary_module]
 assert boundary_out["completion_markers"]==boundary_input["module_markers"][boundary_module]
 assert p["parent_actual_authority"]==boundary_authority
 assert p["order"][:104]==boundary_input["order"] and p["order"][104:]==p["fresh_modules"]==boundary_ret["remaining_kernel_scope"]
 assert set(p["cached_objects"])==set(boundary_input["order"]) and len(p["cached_objects"])==104
 for module in boundary_input["cached_objects"]:
  assert p["cached_objects"][module]==boundary_input["cached_objects"][module] and p["sources"][module]==boundary_input["sources"][module]
 assert p["cached_objects"][boundary_module]==boundary_row["object"]
 assert p["sources"][boundary_module]==dict(boundary_input["sources"][boundary_module],kind="checked_boundary_ci03_dependency")
 assert p["cache_authority"]["checked_boundary_ci03_dependency"]=={"outcome":boundary_authority["outcome"],"retention":boundary_authority["retention"],"actual_binding":boundary_authority["actual_binding"],"cache_append":boundary_authority["cache_append"],"checks":321,"canonical_acceptance":False}
 # CI02 consumes only the sealed CI01 failure and its exact reviewed source repair.
 p=current_ci02_p
 failed_authority=p["prior_ci01_authority"]
 ci01_final_raw=(bundle/"history/late_ci01/runtime_packet.json").read_bytes()
 ci01_peer_raw=(bundle/"history/late_ci01/runtime_peer.json").read_bytes()
 ci01_seal_raw=(bundle/"history/late_ci01/root_actual_seal.json").read_bytes()
 ci01_binding_raw=(bundle/"history/late_ci01/actual_binding.json").read_bytes()
 ci01_out_raw=(bundle/"history/late_ci01/actual_outcome.json").read_bytes()
 ci01_ret_raw=(bundle/"history/late_ci01/actual_retention.json").read_bytes()
 for key,body in (("input",ci01_raw),("runtime_packet",ci01_final_raw),("runtime_peer",ci01_peer_raw),("root_seal",ci01_seal_raw),("actual_binding",ci01_binding_raw),("outcome",ci01_out_raw),("retention",ci01_ret_raw)):
  exact(body,failed_authority[key])
 ci01_final=json.loads(ci01_final_raw);ci01_peer=json.loads(ci01_peer_raw)
 ci01_seal=json.loads(ci01_seal_raw);ci01_binding=json.loads(ci01_binding_raw)
 ci01_out=json.loads(ci01_out_raw);ci01_ret=json.loads(ci01_ret_raw)
 assert ci01_final["case_id"]==ci01_input["case_id"]=="d64b-late-middle-return-seam-ci01"
 assert ci01_peer["status"].startswith("PASS") and ci01_peer["checks_passed"]==1269 and ci01_peer["checks_failed"]==[]
 assert same_pin(ci01_peer["input"],identity(ci01_raw)) and same_pin(ci01_peer["FINAL"],identity(ci01_final_raw))
 assert ci01_seal["status"]=="SEALED_INDEPENDENT_ACTUAL_FAILURE_AUTHORITY"
 assert same_pin(ci01_seal["adopted_binding"],identity(ci01_binding_raw))
 assert same_pin(ci01_seal["adopted_outcome"],identity(ci01_out_raw))
 assert same_pin(ci01_seal["adopted_retention"],identity(ci01_ret_raw))
 assert ci01_seal["independent_checks"]==ci01_binding["checks_passed"]==ci01_out["actual_checks_passed"]==570
 assert ci01_binding["checks_failed"]==ci01_out["actual_checks_failed"]==[]
 assert ci01_binding["root_seal_pending"] is True
 assert ci01_out["proposal_status"]==ci01_ret["proposal_status"]=="PROPOSED_PENDING_ROOT_SEAL"
 assert ci01_out["status"]=="STOPPED_AT_FIRST_FAILURE_ZERO_NEW_OBJECTS"
 assert ci01_ret["status"]=="COMPLETE_SAVED_EVIDENCE_NO_NEW_OBJECTS"
 assert ci01_seal["candidate"]==ci01_out["candidate"]==ci01_ret["candidate"]==p["proposed_base"]["commit"]=="9cee91c9e58350c3c00d8bcfdfed46f81f917c7e"
 assert ci01_seal["tree"]==ci01_out["tree"]==ci01_ret["tree"]==p["proposed_base"]["tree"]=="dff315f6baacf7701d36d49a4bf6cfbc1ad1a3c9"
 assert ci01_seal["run_id"]==ci01_out["run_id"]==ci01_ret["run_id"]=="52211440491"
 assert ci01_seal["job_id"]==ci01_out["job_id"]==ci01_ret["job_id"]=="161456064204"
 assert ci01_seal["original_consumed"] is True and ci01_seal["original_refetch_authorized"] is False
 assert ci01_seal["actual_scope"]=={"selected_sources":108,"cached_sources_reused":104,"selected_packs":34,"global_objects_unchanged":133,"global_packs_unchanged":76,"planned_fresh":4,"compiler_invocations":1,"new_objects":0,"new_packs":0,"new_source_acceptances":0}
 assert ci01_out["planned_invocations"]==4 and ci01_out["compiler_invocations"]==1 and ci01_out["retries"]==0
 assert ci01_out["accepted_new_sources"]==ci01_out["new_clean_audits"]==ci01_out["successful_conditional_original_Q_endpoints"]==0
 assert ci01_out["successful_results"]==ci01_out["new_objects"]==ci01_out["new_packs"]==[]
 assert ci01_ret["cache"]["new_objects"]==ci01_ret["cache"]["new_packs"]==ci01_ret["cache"]["downstream_cache_identities"]==[]
 assert ci01_ret["cache"]["failed_source_cache_identity"] is None and ci01_ret["cache"]["dependency_rebuilds"]==0
 assert ci01_out["failed_result"]["returncode"]==1 and ci01_out["failed_result"]["output"] is None
 assert ci01_out["failed_result"]["wall_timeout"] is False and ci01_out["failed_result"]["error"] is None
 assert ci01_out["failed_source"]["source_accepted"] is False and ci01_out["failed_source"]["output"] is None
 assert [row["module"] for row in ci01_out["unattempted_sources"]]==ci01_input["fresh_modules"][1:]
 assert all(row["status"]=="UNATTEMPTED" and row["output"] is None for row in ci01_out["unattempted_sources"])
 assert ci01_out["preflight"]["status"]=="PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT" and ci01_out["preflight"]["cached_sources"]==104 and ci01_out["preflight"]["packs"]==34
 assert ci01_out["cache_restoration"]["exact_pairs"]==104 and ci01_out["cache_restoration"]["compiler_invocations"]==0
 assert same_pin(ci01_out["input"],identity(ci01_raw)) and same_pin(ci01_out["independent_runtime_review"],identity(ci01_peer_raw))
 assert same_pin(ci01_ret["outcome"],identity(ci01_out_raw)) and same_pin(ci01_ret["actual_binding"],identity(ci01_binding_raw))
 assert same_pin(ci01_seal["selected_cache_unchanged"],p["controls"]["cache_pack_index.json"])
 assert same_pin(ci01_out["selected_cache_index"],p["controls"]["cache_pack_index.json"])
 assert same_pin(ci01_ret["cache"]["selected_before"],p["controls"]["cache_pack_index.json"]) and same_pin(ci01_ret["cache"]["selected_after"],p["controls"]["cache_pack_index.json"])
 assert ci01_ret["cache"]["selected_objects"]==104 and ci01_ret["cache"]["selected_packs"]==34
 assert same_pin(ci01_seal["current_global_unchanged"],p["global_retained_cache"]["cache_index"])
 assert same_pin(ci01_out["input_global_cache_snapshot"],p["global_retained_cache"]["cache_index"])
 assert p["cached_objects"]==ci01_input["cached_objects"] and p["cache_authority"]==ci01_input["cache_authority"]
 assert p["order"]==ci01_input["order"] and p["fresh_modules"]==ci01_input["fresh_modules"]
 assert p["module_audits"]==ci01_input["module_audits"] and p["module_markers"]==ci01_input["module_markers"]
 assert p["limits"]==ci01_input["limits"]==ci01_out["limits"] and p["workflow_limits"]==ci01_input["workflow_limits"]
 assert p["parent_actual_authority"]==ci01_input["parent_actual_authority"]==boundary_authority
 assert p["global_retained_cache"]==ci01_input["global_retained_cache"]
 repair=p["middle_repair"];middle=repair["module"]
 assert middle==p["fresh_modules"][0]==ci01_out["failed_result"]["module"]==ci01_out["failed_source"]["module"]
 assert same_pin(repair["old_source"],ci01_input["sources"][middle]["pin"]) and same_pin(repair["old_source"],ci01_out["failed_result"]["source"])
 assert same_pin(repair["new_source"],p["sources"][middle]["pin"]) and same_pin(repair["new_source"],ci01_seal["source_repair"]["source"])
 assert repair["changed_source_bodies"]==1 and repair["unchanged_source_bodies"]==107 and repair["kernel_accepted"] is False
 repair_packet_raw=(bundle/"source_packets/middle_repair01.json").read_bytes();exact(repair_packet_raw,repair["packet"]);repair_packet=json.loads(repair_packet_raw)
 repair_peer_raw=(bundle/"reviews/source_middle_repair01.json").read_bytes();exact(repair_peer_raw,repair["source_peer"]);repair_peer=json.loads(repair_peer_raw)
 assert repair_peer["status"].startswith("PASS") and repair_peer["checks_passed"]==128 and repair_peer["checks_failed"]==[]
 assert repair_peer["kernel_accepted"] is False and repair_peer["source_review_passed"] is True and repair_peer["independent_source_review_passed"] is True
 assert same_pin(repair_peer["source_packet"],identity(repair_packet_raw)) and same_pin(repair_peer["new_sources"][middle],repair["new_source"])
 assert same_pin(ci01_seal["source_repair"]["packet"],identity(repair_packet_raw)) and same_pin(ci01_seal["source_repair"]["independent_source_peer"],identity(repair_peer_raw))
 assert repair_packet["graph_transform"]["all_other_107_source_bodies_unchanged"] is True and repair_packet["graph_transform"]["imports_unchanged"] is True
 assert same_pin(repair_packet["old_source"]["pin"],repair["old_source"]) and same_pin(repair_packet["new_source"]["pin"],repair["new_source"])
 assert p["sources"][middle]==dict(ci01_input["sources"][middle],pin=repair["new_source"])
 assert all(p["sources"][module]==ci01_input["sources"][module] for module in p["order"] if module!=middle)
 assert p["new_sources"]==dict(ci01_input["new_sources"],**{middle:repair["new_source"]})
 assert p["source_review_contracts"][1:]==ci01_input["source_review_contracts"][1:]
 # CI03 adopts only the exact accepted Middle prefix of CI02 and the reviewed LateMiddle repair.
 p=current_ci03_p
 authority=p["prior_ci02_authority"]
 actual={}
 for key,name in (("runtime_packet","runtime_packet.json"),("runtime_peer","runtime_peer.json"),("actual_binding","actual_binding.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("cache_append","cache_append.json"),("selected_before","cache_pack_index.json")):
  b=(bundle/"history/late_ci02"/name).read_bytes();exact(b,authority[key]);actual[key]=json.loads(b)
 ci02_final=actual["runtime_packet"];ci02_peer=actual["runtime_peer"];ci02_binding=actual["actual_binding"]
 ci02_out=actual["outcome"];ci02_ret=actual["retention"];ci02_append=actual["cache_append"];ci02_index=actual["selected_before"]
 assert ci02_peer["status"].startswith("PASS") and ci02_peer["checks_passed"]==2348 and ci02_peer["checks_failed"]==[]
 assert same_pin(ci02_peer["input"],identity(ci02_raw)) and same_pin(ci02_peer["FINAL"],authority["runtime_packet"])
 assert ci02_final["case_id"]==ci02_input["case_id"] and same_pin(ci02_final["input"],identity(ci02_raw))
 assert ci02_binding["status"]=="PASS_EXACT_ACTUAL_PREFIX_BINDING" and ci02_binding["checks_passed"]==150 and ci02_binding["checks_failed"]==0
 assert ci02_binding["comparison_invocations"]==1 and ci02_binding["compiler_replays"]==0
 assert ci02_out["actual_checks"]==150 and same_pin(ci02_out["actual_binding"],authority["actual_binding"])
 assert ci02_out["status"]=="ACCEPTED_PREFIX_THEN_REJECTED_SOURCE"
 assert ci02_out["candidate"]==ci02_binding["candidate"]==p["proposed_base"]["commit"]=="1e59fe26d89bf6e74aad303ce9d987feb0a0e03e"
 assert p["proposed_base"]["tree"]=="09a82129e4d1ffa88287593530a8ca7da7c75459"
 assert ci02_out["run_id"]==ci02_binding["run_id"]==52220094460 and ci02_out["job_id"]==ci02_binding["job_id"]==161483747232
 assert ci02_out["run_attempt"]==1 and ci02_out["compiler_invocations"]==2 and ci02_out["dependency_rebuilds"]==ci02_out["retries"]==0
 assert len(ci02_out["accepted"])==1 and len(ci02_out["failed"])==1 and len(ci02_out["unattempted"])==2
 assert ci02_binding["accepted"]==ci02_out["accepted"] and ci02_binding["failed"]==ci02_out["failed"] and ci02_binding["unattempted"]==ci02_out["unattempted"]
 accepted=ci02_out["accepted"][0];rejected=ci02_out["failed"][0];accepted_module=accepted["module"]
 assert accepted_module==ci02_input["fresh_modules"][0] and rejected["module"]==ci02_input["fresh_modules"][1]
 assert ci02_out["unattempted"]==ci02_input["fresh_modules"][2:] and rejected["accepted"] is False
 assert same_pin(accepted["source"],ci02_input["sources"][accepted_module]["pin"])
 assert same_pin(rejected["source"],ci02_input["sources"][rejected["module"]]["pin"])
 assert [a["name"] for a in accepted["audits"]]==ci02_input["module_audits"][accepted_module]
 assert all(set(a["axioms"])<=set(p["allowed_axioms"]) for a in accepted["audits"])
 assert len(accepted["audits"])==3 and accepted["markers"]==ci02_input["module_markers"][accepted_module] and accepted["original_Q_endpoints"]==1
 assert ci02_ret["status"]=="FULL_ORIGINAL_AND_COMPILER_LOGS_RETAINED" and ci02_ret["original_endpoint_requests"]==1 and ci02_ret["compiler_replays"]==0
 assert same_pin(ci02_ret["actual_binding"],authority["actual_binding"]) and same_pin(ci02_ret["outcome"],authority["outcome"])
 assert same_pin(ci02_ret["original"],ci02_out["original_consumed_once"]) and same_pin(ci02_ret["manifest"],ci02_out["manifest"])
 assert same_pin(ci02_append["authority"]["actual_binding"],authority["actual_binding"]) and same_pin(ci02_append["authority"]["outcome"],authority["outcome"])
 assert same_pin(ci02_append["authority"]["retention"],authority["retention"]) and same_pin(ci02_append["selected_before"],authority["selected_before"])
 assert same_pin(ci02_input["controls"]["cache_pack_index.json"],authority["selected_before"])
 assert ci02_index["objects"]==boundary_index["objects"]+[boundary_append["object"]] and ci02_index["packs"]==boundary_index["packs"]+[boundary_append["pack"]]
 middle_row=ci02_append["object"];middle_pack=ci02_append["pack"]
 assert middle_row["module"]==accepted_module and same_pin(middle_row["source"],accepted["source"]) and same_pin(middle_row["object"],accepted["object"])
 assert middle_row["pack_id"]==middle_pack["id"]==79 and middle_row["file"]==middle_pack["file"]=="packs/cache_79.json"
 assert middle_row["source_kind"]=="checked_late_ci02_middle_dependency" and middle_row["selector"]==[]
 assert middle_row["data_parts"]==[{"pack_id":79,"selector":[],"data_field":"data"}]
 assert len(ci02_out["object_files"])==1 and same_pin(middle_pack["pin"],ci02_out["object_files"][0]["record"]["pin"])
 assert same_pin(middle_row["compressed_pin"],ci02_out["object_files"][0]["compressed"])
 assert ci02_append["selected_counts"]=={"objects":105,"packs":35} and ci02_append["global_counts"]=={"objects":136,"packs":79}
 assert p["order"]==ci02_input["order"] and p["fresh_modules"]==ci02_input["fresh_modules"][1:]
 assert p["cached_objects"]==dict(ci02_input["cached_objects"],**{accepted_module:accepted["object"]})
 assert p["cache_authority"]==dict(ci02_input["cache_authority"],checked_late_ci02_middle_dependency=authority)
 assert p["sources"][accepted_module]==dict(ci02_input["sources"][accepted_module],kind=middle_row["source_kind"])
 repair=p["late_middle_repair"];repaired=repair["module"]
 assert repaired==rejected["module"]==p["fresh_modules"][0]
 assert same_pin(repair["old_source"],rejected["source"]) and same_pin(repair["new_source"],p["sources"][repaired]["pin"])
 assert p["sources"][repaired]==dict(ci02_input["sources"][repaired],pin=repair["new_source"])
 assert all(p["sources"][m]==ci02_input["sources"][m] for m in p["order"] if m not in (accepted_module,repaired))
 assert p["new_sources"]=={m:p["sources"][m]["pin"] for m in p["fresh_modules"]}
 assert repair["changed_source_bodies"]==1 and repair["unchanged_source_bodies"]==107 and repair["kernel_accepted"] is False
 repaired_packet_raw=(bundle/"source_packets/late_middle_repair01.json").read_bytes();exact(repaired_packet_raw,repair["packet"]);repaired_packet=json.loads(repaired_packet_raw)
 repaired_peer_raw=(bundle/"reviews/source_late_middle_repair01.json").read_bytes();exact(repaired_peer_raw,repair["source_peer"]);repaired_peer=json.loads(repaired_peer_raw)
 assert repaired_peer["status"]=="PASS_SOURCE_API_EXACT_TWO_SITE_REPAIR_KERNEL_PENDING" and repaired_peer["checks_passed"]==367 and repaired_peer["checks_failed"]==[]
 assert repaired_peer["source_review_passed"] is True and repaired_peer["kernel_accepted"] is False and repaired_peer["source_compiled"] is False
 assert same_pin(repaired_peer["packet"],repair["packet"]) and same_pin(repaired_peer["new_sources"][repaired],repair["new_source"])
 assert same_pin(repaired_packet["source"],repair["new_source"]) and same_pin(repaired_packet["old_source"],repair["old_source"])
 assert repaired_packet["scope"]=={"types":10,"changed_proofs":2,"other_complete_declaration_cores":8,"definitions":2,"public_theorem_types":3,"source_inventory":108,"unchanged_source_bodies":107,"audits":3,"markers":1,"conditional_original_Q_endpoints":1,"new_external_Lean_APIs":0}
 assert p["source_review_contracts"][1:]==ci02_input["source_review_contracts"][2:]
 assert repaired_peer["audits"]==p["module_audits"][repaired] and [repaired_peer["marker"]]==p["module_markers"][repaired]
 assert p["module_audits"]=={m:ci02_input["module_audits"][m] for m in p["fresh_modules"]}
 assert p["module_markers"]=={m:ci02_input["module_markers"][m] for m in p["fresh_modules"]}
 assert p["limits"]==ci02_input["limits"] and p["workflow_limits"]==ci02_input["workflow_limits"]
 assert p["parent_actual_authority"]==authority
 stage_raw=(bundle/"history/late_ci03/source_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert [r["module"] for r in stage["current_sources"]]==p["fresh_modules"]
 for row in stage["current_sources"]:
  module=row["module"]
  assert same_pin(row["source"],p["sources"][module]["pin"]) and row["imports"]==p["sources"][module]["imports"]
  assert p["module_audits"][module]==[row["namespace"]+"."+name for name in row["audits"]]
  assert p["module_markers"][module]==[re.fullmatch(r'#eval IO.println "([^"]+)"',marker).group(1) for marker in row["markers"]]
 assert p["module_original_Q_counts"]=={module:1 for module in p["fresh_modules"]}
 assert p["audit_count"]==7 and p["completion_marker_count"]==3 and p["original_Q_endpoint_count"]==3
 assert p["endpoint_categories"]=={"conditional_history_endpoints":3,"generic_First228_interfaces":0,"other_generic_audits":4,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 assert p["global_retained_cache"]=={"objects":136,"packs":79,"authority":authority["retention"],"cache_index":p["controls"]["history/current_global_snapshot.json"]}
 global_raw=(bundle/"history/late_ci03/global_cache_snapshot.json").read_bytes();exact(global_raw,p["global_retained_cache"]["cache_index"]);global_index=json.loads(global_raw)
 assert global_index["selected_object_count"]==136 and global_index["pack_count"]==79
 assert len(global_index["objects"])==136 and len(global_index["packs"])==79
 # CI04 current prefix and repair; all previous validation above used immutable CI03 input.
 p=current_ci04_p
 authority=p["prior_ci03_authority"]
 actual={}
 for key,name in (("runtime_packet","runtime_packet.json"),("runtime_peer","runtime_peer.json"),("actual_binding","actual_binding.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("cache_append","cache_append.json"),("selected_before","cache_pack_index.json")):
  b=(bundle/"history/late_ci03"/name).read_bytes();exact(b,authority[key]);actual[key]=json.loads(b)
 ci03_final=actual["runtime_packet"];ci03_peer=actual["runtime_peer"];ci03_binding=actual["actual_binding"]
 ci03_out=actual["outcome"];ci03_ret=actual["retention"];ci03_append=actual["cache_append"];ci03_index=actual["selected_before"]
 assert ci03_peer["status"]=="PASS_INDEPENDENT_RUNTIME_REVIEW" and ci03_peer["checks_passed"]==4080 and ci03_peer["checks_failed"]==[]
 assert same_pin(ci03_peer["input"],identity(ci03_raw)) and same_pin(ci03_peer["FINAL"],authority["runtime_packet"])
 assert same_pin(ci03_final["input"],identity(ci03_raw)) and ci03_final["case_id"]==ci03_input["case_id"]
 assert ci03_binding["status"]=="PASS" and ci03_binding["checks_passed"]==583 and ci03_binding["checks_failed"]==[]
 assert ci03_binding["comparison_invocations"]==1 and ci03_binding["compiler_invocations_by_observer"]==ci03_binding["original_endpoint_requests_by_observer"]==ci03_binding["opaque_reads"]==0
 assert ci03_out["status"]=="ACCEPTED_PREFIX_STOPPED_AT_NEXT_SOURCE" and same_pin(ci03_out["actual_binding"],authority["actual_binding"])
 assert ci03_out["candidate"]==ci03_binding["candidate"]==p["proposed_base"]["commit"]=="c8ea5ef94d64c5084a3b935fc61ca68a5897466f"
 assert p["proposed_base"]["tree"]=="29bc6b486504e1c064fcf3cd8708ece48e072f37"
 assert ci03_out["run_id"]==ci03_binding["run_id"]==52229273712 and ci03_out["job_id"]==ci03_binding["job_id"]==161513115003
 assert ci03_out["actual_compiler_invocations"]==2 and ci03_out["cached_dependencies"]==105
 assert ci03_out["compiler_replay"] is False and ci03_out["original_endpoint_requests"]==1 and ci03_out["opaque_fetches"]==0
 assert len(ci03_out["accepted"])==1 and len(ci03_out["failed"])==1 and len(ci03_out["unattempted"])==1
 assert ci03_binding["accepted"]==ci03_out["accepted"] and ci03_binding["failed"]==ci03_out["failed"] and ci03_binding["unattempted"]==ci03_out["unattempted"]
 accepted=ci03_out["accepted"][0];rejected=ci03_out["failed"][0];accepted_module=accepted["module"]
 assert accepted_module==ci03_input["fresh_modules"][0] and rejected["module"]==ci03_input["fresh_modules"][1]
 assert ci03_out["unattempted"]==ci03_input["fresh_modules"][2:] and rejected["returncode"]==1 and "object" not in rejected
 assert same_pin(accepted["source"],ci03_input["sources"][accepted_module]["pin"]) and same_pin(rejected["source"],ci03_input["sources"][rejected["module"]]["pin"])
 assert accepted["audits"]==ci03_input["module_audits"][accepted_module] and accepted["markers"]==ci03_input["module_markers"][accepted_module] and accepted["original_Q_count"]==1
 assert same_pin(ci03_ret["actual"],authority["actual_binding"]) and same_pin(ci03_ret["outcome"],authority["outcome"])
 assert same_pin(ci03_ret["original"],ci03_out["original"]) and same_pin(ci03_ret["manifest"],ci03_out["manifest"])
 assert ci03_ret["original_consumed_once"] is True and ci03_ret["compiler_replay"] is False
 assert ci03_ret["opaque_parts_fetched"]==ci03_ret["opaque_parts_decompressed"]==0
 assert same_pin(ci03_append["actual"],authority["actual_binding"]) and ci03_append["opaque_reads"]==0
 assert ci03_append["old_objects_preserved"] is True and ci03_append["old_packs_preserved"] is True
 assert ci03_append["old_object_count"]==136 and ci03_append["new_object_count"]==137 and ci03_append["old_pack_count"]==79 and ci03_append["new_pack_count"]==80
 late_middle_row=ci03_append["added_object"];late_middle_pack=ci03_append["added_pack"]
 assert late_middle_row["module"]==accepted_module and same_pin(late_middle_row["source"],accepted["source"]) and same_pin(late_middle_row["object"],accepted["object"])
 assert late_middle_row["pack_id"]==late_middle_pack["id"]==80 and late_middle_row["file"]==late_middle_pack["file"]=="packs/cache_80.json"
 assert late_middle_row["source_kind"]=="checked_late_ci03_middle_port_dependency" and late_middle_row["selector"]==[]
 assert late_middle_row["data_parts"]==[{"pack_id":80,"selector":[],"data_field":"data"}]
 assert same_pin(ci03_input["controls"]["cache_pack_index.json"],authority["selected_before"])
 assert ci03_index["objects"]==ci02_index["objects"]+[middle_row] and ci03_index["packs"]==ci02_index["packs"]+[middle_pack]
 assert p["order"]==ci03_input["order"] and p["fresh_modules"]==ci03_input["fresh_modules"][1:]
 assert p["cached_objects"]==dict(ci03_input["cached_objects"],**{accepted_module:accepted["object"]})
 assert p["cache_authority"]==dict(ci03_input["cache_authority"],checked_late_ci03_middle_port_dependency=authority)
 assert p["sources"][accepted_module]==dict(ci03_input["sources"][accepted_module],kind=late_middle_row["source_kind"])
 repair=p["late_return_repair"];repaired=repair["module"]
 assert repaired==rejected["module"]==p["fresh_modules"][0]
 assert same_pin(repair["old_source"],rejected["source"]) and same_pin(repair["new_source"],p["sources"][repaired]["pin"])
 assert p["sources"][repaired]==dict(ci03_input["sources"][repaired],pin=repair["new_source"])
 assert all(p["sources"][m]==ci03_input["sources"][m] for m in p["order"] if m not in (accepted_module,repaired))
 assert p["new_sources"]=={m:p["sources"][m]["pin"] for m in p["fresh_modules"]}
 assert repair["changed_source_bodies"]==1 and repair["unchanged_source_bodies"]==107 and repair["kernel_accepted"] is False
 repair_raw=(bundle/"source_packets/late_return_repair01.json").read_bytes();exact(repair_raw,repair["packet"]);repair_packet=json.loads(repair_raw)
 repair_peer_raw=(bundle/"reviews/source_late_return_repair01.json").read_bytes();exact(repair_peer_raw,repair["source_peer"]);repair_peer=json.loads(repair_peer_raw)
 assert repair_peer["status"]=="PASS_SOURCE_API_KERNEL_PENDING" and repair_peer["checks_passed"]==410 and repair_peer["checks_failed"]==[] and repair_peer["source_review_passed"] is True
 assert same_pin(repair_peer["packet"],repair["packet"]) and same_pin(repair_peer["new_sources"][repaired],repair["new_source"])
 assert same_pin(repair_packet["source"],repair["new_source"]) and same_pin(repair_peer["old_source"],repair["old_source"])
 assert p["source_review_contracts"][1:]==ci03_input["source_review_contracts"][2:]
 assert p["module_audits"]=={m:ci03_input["module_audits"][m] for m in p["fresh_modules"]}
 assert p["module_markers"]=={m:ci03_input["module_markers"][m] for m in p["fresh_modules"]}
 assert p["limits"]==ci03_input["limits"] and p["workflow_limits"]==ci03_input["workflow_limits"] and p["parent_actual_authority"]==authority
 stage_raw=(bundle/"source_packets/late_chain_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert [r["module"] for r in stage["current_sources"]]==p["fresh_modules"]
 for row in stage["current_sources"]:
  module=row["module"]
  assert same_pin(row["source"],p["sources"][module]["pin"]) and row["imports"]==p["sources"][module]["imports"]
  assert p["module_audits"][module]==[row["namespace"]+"."+name for name in row["audits"]]
  assert p["module_markers"][module]==[re.fullmatch(r'#eval IO.println "([^"]+)"',marker).group(1) for marker in row["markers"]]
 assert p["module_original_Q_counts"]=={module:1 for module in p["fresh_modules"]}
 assert p["audit_count"]==4 and p["completion_marker_count"]==p["original_Q_endpoint_count"]==2
 assert p["endpoint_categories"]=={"conditional_history_endpoints":2,"generic_First228_interfaces":0,"other_generic_audits":2,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==p["new_mathematical_credit_for_reconstruction"]==0
 assert p["global_retained_cache"]=={"objects":137,"packs":80,"authority":authority["retention"],"cache_index":p["controls"]["history/current_global_snapshot.json"]}
 global_raw=(bundle/"history/current_global_snapshot.json").read_bytes();exact(global_raw,p["global_retained_cache"]["cache_index"]);global_index=json.loads(global_raw)
 assert global_index["selected_object_count"]==137 and global_index["pack_count"]==80
 assert len(global_index["objects"])==137 and len(global_index["packs"])==80
 assert same_pin(ci03_append["current"],p["global_retained_cache"]["cache_index"])
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==106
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
 assert p["selected_source_count"]==108 and p["selected_checked_parents"]==106
 assert selected["order"]==p["selected_modules"]==[m for m in p["order"] if m not in p["cache_only_modules"]]
 assert len(selected["sources"])==108 and set(selected["sources"])==set(selected["order"])
 assert selected["counts"]=={"sources":108,"accepted_dependencies":73,"locally_checked_dependencies":33,"new_uncompiled":2}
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
 assert index["pack_count"]==36 and index["selected_object_count"]==106
 assert len(index["packs"])==36 and len(index["objects"])==106
 assert [r["module"] for r in index["objects"]]==p["order"][:106]
 assert len({r["module"] for r in index["objects"]})==106 and len({r["id"] for r in index["packs"]})==36
 assert same_pin(index["prior_index"],authority["selected_before"])
 # Inherited selected-index annotations remain historical; the new actual binding is explicit.
 assert same_pin(index["current_append"],ci03_index["current_append"])
 assert same_pin(index["late_ci03_actual"],authority["actual_binding"])
 assert index["objects"]==ci03_index["objects"]+[late_middle_row]
 assert index["packs"]==ci03_index["packs"]+[late_middle_pack]
 global_objects={r["module"]:r for r in global_index["objects"]}
 for r in index["objects"]:
  assert r["module"] in global_objects
  assert same_pin(r["source"],global_objects[r["module"]]["source"]) and same_pin(r["object"],global_objects[r["module"]]["object"])
 used_pack_ids={r["pack_id"] for r in index["objects"]}
 used_pack_ids.update(part["pack_id"] for row in index["objects"] for part in row.get("data_parts",[]))
 assert {r["id"] for r in index["packs"]}==used_pack_ids
 assert all(p["sources"][r["module"]]["kind"]==(boundary_input["sources"][r["module"]]["kind"] if r["module"] in boundary_input["cached_objects"] else r["source_kind"]) for r in index["objects"])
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":106,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
