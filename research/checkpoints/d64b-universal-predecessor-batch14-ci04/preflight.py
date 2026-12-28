#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-universal-predecessor-batch14-ci04"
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
 assert p["cache_count"]==129 and len(p["fresh_modules"])==14
 assert len(p["order"])==129+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 # Validate the complete prior CI03 chain against its immutable input.
 current_batch14_p=p
 prior_batch_ci03_raw=(bundle/"history/batch15_ci03/input.json").read_bytes()
 exact(prior_batch_ci03_raw,p["batch_ci03_authority"]["input"])
 prior_batch_ci03=json.loads(prior_batch_ci03_raw)
 assert prior_batch_ci03["case_id"]=="d64b-universal-predecessor-batch15-ci03"
 p=prior_batch_ci03
 # Keep the entire prior CI02 metadata validator on its exact immutable input.
 current_batch15_p=p
 prior_batch_ci02_raw=(bundle/"history/batch16_ci02/input.json").read_bytes()
 exact(prior_batch_ci02_raw,p["batch_ci02_authority"]["input"])
 prior_batch_ci02=json.loads(prior_batch_ci02_raw)
 assert prior_batch_ci02["case_id"]=="d64b-universal-predecessor-batch16-ci02"
 p=prior_batch_ci02
 # Keep every historical CI04 guard on its exact historical input.
 batch_p=p
 batch_ci04_raw=(bundle/"history/phase57_ci04/input.json").read_bytes()
 exact(batch_ci04_raw,p["phase57_ci04_authority"]["input"])
 batch_ci04_input=json.loads(batch_ci04_raw)
 assert batch_ci04_input["case_id"]=="d64b-phase59-phase57-physical-middle-ci04"
 p=batch_ci04_input
 # Preserve the consumed two-source input for its unchanged historical validator.
 phase57_ci04_p=p
 prior_phase57_ci03_raw=(bundle/"history/phase57_ci03/ci_input.json").read_bytes()
 exact(prior_phase57_ci03_raw,p["phase57_ci03_authority"]["input"])
 phase57_ci03_p=json.loads(prior_phase57_ci03_raw)
 assert phase57_ci03_p["case_id"]=="d64b-phase59-phase57-physical-middle-ci03"
 p=phase57_ci03_p
 prior_phase57_ci02_raw=(bundle/"history/phase57_ci02/ci_input.json").read_bytes()
 exact(prior_phase57_ci02_raw,p["phase57_ci02_authority"]["input"])
 phase57_ci02_p=json.loads(prior_phase57_ci02_raw)
 assert phase57_ci02_p["case_id"]=="d64b-phase59-phase57-physical-middle-ci02"
 prior_phase5957_raw=(bundle/"history/phase5957_ci01/ci_input.json").read_bytes()
 exact(prior_phase5957_raw,p["phase5957_ci01_authority"]["input"])
 prior_phase5957=json.loads(prior_phase5957_raw)
 assert prior_phase5957["case_id"]=="d64b-phase59-phase57-physical-middle-ci01"
 assert prior_phase5957["cache_count"]==105 and len(prior_phase5957["fresh_modules"])==2
 p=prior_phase5957
 # Retain the exact Phase60 metadata validator against its consumed successful input.
 phase5957_p=p
 phase60_input_raw=(bundle/"history/phase60_ci01/ci_input.json").read_bytes()
 exact(phase60_input_raw,p["phase60_ci01_authority"]["input"])
 phase60_input=json.loads(phase60_input_raw)
 assert phase60_input["case_id"]=="d64b-phase60-nine-odd-boundary-ci01"
 assert phase60_input["cache_count"]==104 and len(phase60_input["fresh_modules"])==1
 p=phase60_input
 # Run the unchanged Boundary validator against its exact successful input.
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
 # Restore the single-fresh scope and bind the actual accepted Boundary append.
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
 assert p["order"][:104]==boundary_input["order"] and p["order"][104:]==p["fresh_modules"]
 assert p["fresh_modules"]==["P196.N228ClosingPrefix85.Phase60NineOddBoundary"]
 assert not set(p["fresh_modules"]) & set(boundary_ret["remaining_kernel_scope"])
 assert set(p["cached_objects"])==set(boundary_input["order"]) and len(p["cached_objects"])==104
 for module in boundary_input["cached_objects"]:
  assert p["cached_objects"][module]==boundary_input["cached_objects"][module] and p["sources"][module]==boundary_input["sources"][module]
 assert p["cached_objects"][boundary_module]==boundary_row["object"]
 assert p["sources"][boundary_module]==dict(boundary_input["sources"][boundary_module],kind="checked_boundary_ci03_dependency")
 assert p["cache_authority"]["checked_boundary_ci03_dependency"]=={"outcome":boundary_authority["outcome"],"retention":boundary_authority["retention"],"actual_binding":boundary_authority["actual_binding"],"cache_append":boundary_authority["cache_append"],"checks":321,"canonical_acceptance":False}
 stage_raw=(bundle/"source_packets/phase60_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 module="P196.N228ClosingPrefix85.Phase60NineOddBoundary"
 assert stage["schema"]=="d64b-phase60-nine-odd-runtime-stage-v1" and stage["module"]==module
 assert p["fresh_modules"]==[module] and len(p["order"])==105
 assert same_pin(stage["source"],p["source"]) and stage["imports"]==p["sources"][module]["imports"]==["P196.N228ClosingPrefix85.Phase37SixEightWrapReturn"]
 assert stage["audits"]==p["module_audits"][module] and stage["markers"]==p["module_markers"][module]
 assert stage["required_parent_count"]==100 and stage["selected_source_count"]==101
 assert len(stage["required_parent_modules"])==len(set(stage["required_parent_modules"]))==100
 assert set(stage["required_parent_modules"])==set(p["selected_modules"])-{module}
 assert stage["selected_modules"]==p["selected_modules"] and stage["cached_extra_modules"]==p["cache_only_modules"]
 assert stage["retained_cache_objects"]==104 and stage["retained_cache_packs"]==34
 assert same_pin(stage["accepted_cache_index"],p["controls"]["cache_pack_index.json"])
 assert stage["accepted_boundary_actual"]==boundary_authority
 assert stage["primary_pack_references"]==29 and stage["physical_pack_containers"]==30
 assert len(stage["required_primary_pack_ids"])==29 and len(stage["required_physical_pack_ids"])==30
 phase_peer_raw=(bundle/"reviews/phase60_source.json").read_bytes();exact(phase_peer_raw,stage["source_peer"]);phase_peer=json.loads(phase_peer_raw)
 assert phase_peer["status"].startswith("PASS") and phase_peer["source_review_passed"] is True and phase_peer["independent_source_review_passed"] is True
 assert phase_peer["checks_passed"]==1996 and phase_peer["checks_failed"]==[]
 assert same_pin(phase_peer["new_sources"][module],p["source"]) and same_pin(phase_peer["source_packet"],stage["source_packet"])
 assert same_pin(phase_peer["complete_sources"],stage["source_graph"]) and same_pin(phase_peer["source_closure"],stage["issued_source_closure"])
 assert phase_peer["audits"]==p["module_audits"][module] and [phase_peer["marker"]]==p["module_markers"][module]
 assert phase_peer["pack_layout_qualification"]["primary_pack_references"]==29 and phase_peer["pack_layout_qualification"]["physical_part_containers_required"]==30
 template_input_raw=(bundle/"history/late_chain_ci01/ci_input.json").read_bytes();exact(template_input_raw,p["runtime_template_authority"]["input"]);template_input=json.loads(template_input_raw)
 template_packet_raw=(bundle/"history/late_chain_ci01/runtime_packet.json").read_bytes();exact(template_packet_raw,p["runtime_template_authority"]["runtime_packet"])
 template_peer_raw=(bundle/"history/late_chain_ci01/runtime_peer.json").read_bytes();exact(template_peer_raw,p["runtime_template_authority"]["runtime_peer"]);template_peer=json.loads(template_peer_raw)
 assert template_peer["status"].startswith("PASS") and template_peer["checks_passed"]==1269 and template_peer["checks_failed"]==[]
 assert same_pin(template_peer["input"],identity(template_input_raw)) and same_pin(template_peer["FINAL"],identity(template_packet_raw))
 assert same_pin(template_peer["tree_index"],p["runtime_template_authority"]["tree_index"])
 assert template_input["cache_count"]==p["cache_count"]==104 and template_input["cached_objects"]==p["cached_objects"]
 assert template_input["proposed_base"]==p["proposed_base"] and template_input["boundary_ci03_authority"]==boundary_authority
 assert template_input["limits"]==p["limits"] and template_input["workflow_limits"]==p["workflow_limits"]
 assert template_input["order"][:104]==p["order"][:104] and len(template_input["fresh_modules"])==4
 assert all(m not in p["sources"] for m in template_input["fresh_modules"])
 assert p["module_original_Q_counts"]=={module:1}
 assert p["audit_count"]==2 and p["completion_marker_count"]==1 and p["original_Q_endpoint_count"]==1
 assert p["endpoint_categories"]=={"conditional_history_endpoints":0,"generic_First228_interfaces":1,"other_generic_audits":1,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 assert p["global_retained_cache"]=={"objects":133,"packs":76,"authority":boundary_authority["retention"],"cache_index":boundary_authority["global_after"]}
 # Restore the new two-source scope and bind accepted Phase60 without recompilation.
 p=phase5957_p
 phase60_authority=p["phase60_ci01_authority"]
 phase60_records={}
 for label,name in (("input","ci_input.json"),("selected_cache_index","cache_pack_index.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("actual_binding","actual_binding.json"),("cache_append","cache_append.json"),("runtime_peer","runtime_peer.json"),("runtime_packet","runtime_packet.json"),("tree_index","tree_index.json"),("global_after","global_cache_snapshot.json")):
  data=(bundle/"history/phase60_ci01"/name).read_bytes();exact(data,phase60_authority[label]);phase60_records[label]=(data,json.loads(data))
 phase60_index_raw,phase60_index=phase60_records["selected_cache_index"]
 phase60_out_raw,phase60_out=phase60_records["outcome"]
 phase60_ret_raw,phase60_ret=phase60_records["retention"]
 phase60_actual_raw,phase60_actual=phase60_records["actual_binding"]
 phase60_append_raw,phase60_append=phase60_records["cache_append"]
 phase60_peer_raw,phase60_peer=phase60_records["runtime_peer"]
 global_snapshot_raw,global_snapshot=phase60_records["global_after"]
 assert phase60_records["input"][0]==phase60_input_raw
 assert phase60_out["status"]=="ACCEPTED_EXACT_SOURCE_LEAN0"
 assert phase60_actual["status"]=="PASS_ACTUAL_LEAN_SOURCE_BINDING" and phase60_actual["checks_passed"]==377 and phase60_actual["checks_failed"]==0
 assert phase60_ret["status"]=="COMPLETE_ORIGINAL_AND_LOGS_RETAINED"
 assert phase60_peer["status"].startswith("PASS") and phase60_peer["checks_passed"]==4068 and phase60_peer["checks_failed"]==[]
 assert same_pin(phase60_peer["input"],identity(phase60_input_raw))
 assert phase60_out["candidate"]==phase60_actual["candidate"]==p["proposed_base"]["commit"]=="50cc6c67eaafae5be91c1805588b440f39e5723f"
 assert phase60_out["tree"]==p["proposed_base"]["tree"]=="a37adfc6ef71e44cb386bd9a181ae0f7e960e3f4"
 assert phase60_out["run_id"]==phase60_actual["run_id"]==52218096352 and phase60_out["job_id"]==phase60_actual["job_id"]==161477350942
 assert phase60_out["run_attempt"]==1 and phase60_out["returncode"]==0
 assert phase60_out["cached_objects"]==104 and phase60_out["dependency_builds"]==phase60_out["compiler_retries"]==0 and phase60_out["fresh_compiler_invocations"]==1
 assert phase60_out["kernel_acceptance"] is True and phase60_actual["source_accepted"] is True and phase60_out["canonical_acceptance"] is False
 assert same_pin(phase60_out["actual_binding"],identity(phase60_actual_raw)) and same_pin(phase60_ret["actual_binding"],identity(phase60_actual_raw))
 assert same_pin(phase60_ret["outcome"],identity(phase60_out_raw)) and same_pin(phase60_out["runtime_peer"],identity(phase60_peer_raw))
 assert phase60_ret["original_endpoint_requests"]==1 and phase60_ret["compiler_replays"]==0
 assert phase60_ret["envelope_fetched"] is False and phase60_ret["opaque_pack_fetched"] is False
 assert same_pin(phase60_out["original_consumed_once"],phase60_authority["original_consumed"])
 assert len(phase60_ret["new_objects"])==1 and phase60_ret["new_objects"][0]["audit_passed"] is True and phase60_ret["new_objects"][0]["dependency_rebuild"] is False
 assert same_pin(phase60_ret["new_objects"][0]["record"]["pin"],phase60_out["pack"])
 phase60_module="P196.N228ClosingPrefix85.Phase60NineOddBoundary"
 assert phase60_input["fresh_modules"]==[phase60_module] and len(phase60_input["order"])==105
 phase60_row=phase60_append["object"];phase60_pack=phase60_append["pack"]
 assert phase60_row["module"]==phase60_out["module"]==phase60_module
 assert phase60_append["status"]=="ACCEPTED_METADATA_ONLY_APPEND" and phase60_append["selected_after_counts"]["objects"]==105 and phase60_append["selected_after_counts"]["packs"]==35
 assert phase60_append["authority"]["actual_binding"]==phase60_authority["actual_binding"] and phase60_append["authority"]["outcome"]==phase60_authority["outcome"] and phase60_append["authority"]["retention"]==phase60_authority["retention"]
 assert same_pin(phase60_append["selected_before"],identity(phase60_index_raw)) and same_pin(phase60_input["controls"]["cache_pack_index.json"],identity(phase60_index_raw))
 assert phase60_index["selected_object_count"]==104 and phase60_index["pack_count"]==34
 assert phase60_index["objects"]==boundary_index["objects"]+[boundary_append["object"]] and phase60_index["packs"]==boundary_index["packs"]+[boundary_append["pack"]]
 for pin in (phase60_out["source"],phase60_actual["source"],phase60_input["sources"][phase60_module]["pin"]):
  assert same_pin(pin,phase60_row["source"])
 for pin in (phase60_out["object"],phase60_actual["object"],phase60_ret["new_objects"][0]["object"]):
  assert same_pin(pin,phase60_row["object"])
 assert same_pin(phase60_out["pack"],phase60_pack["pin"]) and same_pin(phase60_actual["pack"],phase60_pack["pin"])
 assert same_pin(phase60_out["compressed"],phase60_row["compressed_pin"])
 assert phase60_row["pack_id"]==phase60_pack["id"]==78 and phase60_row["file"]==phase60_pack["file"]=="packs/cache_78.json"
 assert phase60_row["selector"]==[] and phase60_row["data_parts"]==[{"pack_id":78,"selector":[],"data_field":"data"}]
 assert phase60_row["source_kind"]=="checked_phase60_ci01_dependency"
 assert phase60_out["audits"]==phase60_actual["audits"] and len(phase60_out["audits"])==2
 assert [r["name"] for r in phase60_out["audits"]]==phase60_input["module_audits"][phase60_module]
 assert all(set(r["axioms"])<=set(p["allowed_axioms"]) and "sorryAx" not in r["axioms"] for r in phase60_out["audits"])
 assert [phase60_out["marker"]]==phase60_input["module_markers"][phase60_module] and phase60_actual["marker"]==phase60_out["marker"]
 assert phase60_out["original_Q_endpoints"]==phase60_actual["original_Q_endpoints"]==1
 assert p["parent_actual_authority"]==phase60_authority
 assert p["order"][:105]==phase60_input["order"] and len(p["order"])==107
 assert set(p["cached_objects"])==set(phase60_input["order"]) and p["cache_count"]==105
 for module in phase60_input["cached_objects"]:
  assert p["cached_objects"][module]==phase60_input["cached_objects"][module] and p["sources"][module]==phase60_input["sources"][module]
 assert p["cached_objects"][phase60_module]==phase60_row["object"]
 assert p["sources"][phase60_module]==dict(phase60_input["sources"][phase60_module],kind="checked_phase60_ci01_dependency")
 assert p["cache_authority"]["checked_phase60_ci01_dependency"]=={"outcome":phase60_authority["outcome"],"retention":phase60_authority["retention"],"actual_binding":phase60_authority["actual_binding"],"cache_append":phase60_authority["cache_append"],"checks":377,"canonical_acceptance":False}
 assert p["prior_runtime_review"]==phase60_authority["runtime_peer"]
 stage_raw=(bundle/"source_packets/phase5957_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 fresh=["P196.N228ClosingPrefix85.Phase59OddPredecessor","P196.N228ClosingPrefix85.Phase57PhysicalMiddle"]
 assert stage["schema"]=="d64b-phase59-phase57-runtime-stage-v1" and stage["fresh_modules"]==p["fresh_modules"]==fresh
 assert p["leaf"]==fresh[-1] and p["order"][-2:]==fresh
 assert p["sources"][fresh[0]]["imports"]==[phase60_module]
 assert p["sources"][fresh[1]]["imports"]==[fresh[0],"P196.N228ClosingPrefix85.AlignedPortTerminals"]
 assert stage["new_sources"]==p["new_sources"]=={m:p["sources"][m]["pin"] for m in fresh}
 assert stage["audits"]==p["module_audits"] and stage["markers"]==p["module_markers"]
 assert stage["source_checks"]=={fresh[0]:1105,fresh[1]:3105}
 for label,module,checks in (("phase59",fresh[0],1105),("phase57",fresh[1],3105)):
  peer_raw=(bundle/"reviews"/(label+"_source.json")).read_bytes();exact(peer_raw,stage["source_peers"][module]);peer=json.loads(peer_raw)
  packet_raw=(bundle/"source_packets"/(label+".json")).read_bytes();exact(packet_raw,stage["source_packets"][module]);packet=json.loads(packet_raw)
  assert peer["status"]=="PASS_INDEPENDENT_SOURCE_API_REVIEW" and peer["checks_passed"]==checks and peer["checks_failed"]==[]
  assert peer["source_review_passed"] is True and peer["independent_source_review_passed"] is True
  assert same_pin(peer["source"],p["sources"][module]["pin"]) and same_pin(peer["new_sources"][module],p["sources"][module]["pin"])
  assert same_pin(peer["source_packet"],identity(packet_raw)) and same_pin(packet["source"],p["sources"][module]["pin"])
  assert packet["module"]==module and packet["imports"]==p["sources"][module]["imports"] and packet["qualified_audits"]==p["module_audits"][module]
  assert packet["completion_markers"]==p["module_markers"][module] and peer["original_Q_endpoints"]==1
  if label=="phase59":
   assert peer["audits"]=={"count":2,"names":p["module_audits"][module],"kernel_results_available":False}
   assert peer["marker"]=={"count":1,"kind":"literal #check string","value":p["module_markers"][module][0]}
  else:
   assert peer["audits"]==p["module_audits"][module] and [peer["marker"]]==p["module_markers"][module]
 assert stage["required_parent_count"]==101 and stage["selected_source_count"]==103
 assert len(stage["required_parent_modules"])==len(set(stage["required_parent_modules"]))==101
 assert set(stage["required_parent_modules"])==set(p["selected_modules"])-set(fresh)
 assert stage["selected_modules"]==p["selected_modules"] and stage["cached_extra_modules"]==p["cache_only_modules"]
 assert stage["retained_cache_objects"]==105 and stage["retained_cache_packs"]==35
 assert same_pin(stage["accepted_cache_index"],p["controls"]["cache_pack_index.json"])
 assert stage["accepted_phase60_actual"]==phase60_authority
 assert stage["primary_pack_references"]==30 and stage["physical_pack_containers"]==31
 assert len(stage["required_primary_pack_ids"])==30 and len(stage["required_physical_pack_ids"])==31
 assert p["module_original_Q_counts"]=={m:1 for m in fresh} and p["audit_count"]==4 and p["completion_marker_count"]==2 and p["original_Q_endpoint_count"]==2
 assert p["endpoint_categories"]=={"conditional_history_endpoints":0,"generic_First228_interfaces":2,"other_generic_audits":2,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 assert p["global_retained_cache"]=={"objects":135,"packs":78,"authority":phase60_authority["retention"],"cache_index":phase60_authority["global_after"]}
 assert global_snapshot["selected_object_count"]==135 and global_snapshot["pack_count"]==78
 assert phase60_out["seconds"]==phase60_actual["compiler_seconds"] and 0<phase60_out["seconds"]<1200
 # Restore the one-fresh repair scope; preserve the consumed CI01 validator above.
 p=phase57_ci02_p
 ci01_authority=p["phase5957_ci01_authority"]
 ci01_records={}
 for label,name in (("input","ci_input.json"),("runtime_packet","runtime_packet.json"),("tree_index","tree_index.json"),("runtime_peer","runtime_peer.json"),("selected_before","cache_pack_index.json"),("actual_binding","actual_binding.json"),("format_qualification","actual_format_qualification.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("cache_append","cache_append.json"),("global_after","global_cache_snapshot.json")):
  data=(bundle/"history/phase5957_ci01"/name).read_bytes();exact(data,ci01_authority[label]);ci01_records[label]=(data,json.loads(data))
 ci01_input_raw,ci01_input=ci01_records["input"]
 ci01_index_raw,ci01_index=ci01_records["selected_before"]
 ci01_peer_raw,ci01_peer=ci01_records["runtime_peer"]
 ci01_actual_raw,ci01_actual=ci01_records["actual_binding"]
 ci01_format_raw,ci01_format=ci01_records["format_qualification"]
 ci01_out_raw,ci01_out=ci01_records["outcome"]
 ci01_ret_raw,ci01_ret=ci01_records["retention"]
 ci01_append_raw,ci01_append=ci01_records["cache_append"]
 ci01_global_raw,ci01_global=ci01_records["global_after"]
 assert ci01_input_raw==prior_phase5957_raw and ci01_input==prior_phase5957
 assert ci01_peer["status"]=="PASS_INDEPENDENT_RUNTIME_REVIEW" and ci01_peer["checks_passed"]==2612 and ci01_peer["checks_failed"]==[]
 assert same_pin(ci01_peer["input"],identity(ci01_input_raw)) and same_pin(ci01_peer["FINAL"],ci01_authority["runtime_packet"])
 assert same_pin(ci01_peer["tree_index"],ci01_authority["tree_index"]) and ci01_peer["operations"]["compiler_invocations"]==0
 assert ci01_out["status"]=="ACCEPT_PHASE59_REJECT_TIMED_OUT_PHASE57"
 assert ci01_actual["status"]=="HOLD" and ci01_actual["checks_passed"]==580
 assert ci01_actual["checks_failed"]==ci01_format["preserved_main_false_rows"]==ci01_out["retained_observer_false_rows"]
 assert [r["name"] for r in ci01_actual["checks_failed"]]==["markers:P196.N228ClosingPrefix85.Phase59OddPredecessor","audit_names:P196.N228ClosingPrefix85.Phase57PhysicalMiddle"]
 assert ci01_format["status"]=="PASS" and ci01_format["checks_passed"]==19 and ci01_format["checks_failed"]==[]
 assert ci01_format["preserved_main_passes"]==580 and same_pin(ci01_format["main_result"],identity(ci01_actual_raw))
 assert ci01_actual["comparison_invocations"]==ci01_format["comparison_invocations"]==1
 assert ci01_out["effective_checks"]==ci01_authority["checks"]==ci01_append["authority"]["checks"]==599
 assert same_pin(ci01_out["actual"],identity(ci01_actual_raw)) and same_pin(ci01_ret["actual"],identity(ci01_actual_raw))
 assert same_pin(ci01_out["format_qualification"],identity(ci01_format_raw)) and same_pin(ci01_ret["narrow"],identity(ci01_format_raw))
 assert same_pin(ci01_ret["outcome"],identity(ci01_out_raw)) and ci01_ret["no_replay"] is True
 assert ci01_out["candidate"]==ci01_actual["candidate"]==p["proposed_base"]["commit"]=="7cca28d1ef9563aacea718540837c2055eac5a46"
 assert ci01_out["tree"]==p["proposed_base"]["tree"]=="7385a0b1be8df904431137416b858c80561bd915"
 assert ci01_out["run_id"]==ci01_actual["run_id"]==52229590037 and ci01_out["job_id"]==ci01_actual["job_id"]==161514118275
 assert ci01_out["job_conclusion"]=="failure" and ci01_out["original_requests"]==1
 assert ci01_out["source_compiler_replays"]==ci01_out["opaque_object_reads"]==ci01_ret["opaque_pack_reads"]==0
 assert ci01_actual["actual_compiler_invocations"]==2 and ci01_actual["cached_dependencies"]==105
 assert ci01_actual["qualified_audits"]==ci01_out["accepted_audits"]==2
 assert ci01_actual["completion_markers"]==ci01_out["accepted_completion_markers"]==1
 assert ci01_actual["original_Q_endpoints"]==ci01_out["accepted_original_Q_conditional_interfaces"]==1
 assert same_pin(ci01_out["original"],ci01_ret["original"]) and same_pin(ci01_out["original"],ci01_authority["original_consumed"])
 assert same_pin(ci01_out["manifest"],ci01_ret["manifest"]) and same_pin(ci01_out["complete_records"],ci01_ret["records"])
 assert len(ci01_out["accepted"])==len(ci01_actual["accepted"])==len(ci01_out["failed"])==1
 assert ci01_out["accepted"]==ci01_actual["accepted"] and ci01_out["failed"]==ci01_actual["failed"] and ci01_actual["unattempted"]==[]
 phase59_module="P196.N228ClosingPrefix85.Phase59OddPredecessor"
 phase57_module="P196.N228ClosingPrefix85.Phase57PhysicalMiddle"
 phase59_result=ci01_out["accepted"][0];phase57_failure=ci01_out["failed"][0]
 phase59_row=ci01_append["new_object"];phase59_pack=ci01_append["new_pack"]
 assert phase59_result["module"]==phase59_row["module"]==phase59_module
 assert phase57_failure["module"]==phase57_module and phase57_failure["returncode"]==-9 and phase57_failure["seconds"]>1200
 assert "object" not in phase57_failure and ci01_ret["failed_object"] is None
 assert phase57_failure["log"]["bytes"]==0 and same_pin(phase57_failure["log"],ci01_ret["failed_log"])
 assert same_pin(phase57_failure["source"],ci01_input["sources"][phase57_module]["pin"]) and same_pin(phase57_failure["source"],ci01_ret["failed_source"])
 assert p["source"]!=phase57_failure["source"] and ci01_ret["timeout_seconds"]==phase57_failure["seconds"]
 for pin in (phase59_result["source"],ci01_ret["accepted_source"],ci01_input["sources"][phase59_module]["pin"],ci01_append["authority"]["accepted_source"]):
  assert same_pin(pin,phase59_row["source"])
 for pin in (phase59_result["object"],ci01_ret["accepted_object"],ci01_append["authority"]["accepted_object"]):
  assert same_pin(pin,phase59_row["object"])
 assert phase59_result["audits"]==ci01_input["module_audits"][phase59_module] and len(phase59_result["audits"])==2
 assert phase59_result["markers"]==ci01_input["module_markers"][phase59_module] and phase59_result["original_Q_count"]==1
 assert 0<phase59_result["seconds"]<1200 and same_pin(ci01_ret["new_opaque_pack"],phase59_pack["pin"])
 assert same_pin(ci01_ret["compressed"],phase59_row["compressed_pin"])
 assert phase59_pack["id"]==phase59_row["pack_id"]==81 and phase59_pack["file"]==phase59_row["file"]=="packs/cache_81.json"
 assert phase59_row["source_kind"]=="checked_phase59_ci01_dependency" and phase59_row["selector"]==[]
 assert phase59_row["data_parts"]==[{"pack_id":81,"selector":[],"data_field":"data"}]
 assert same_pin(ci01_append["authority"]["outcome"],identity(ci01_out_raw)) and same_pin(ci01_append["authority"]["retention"],identity(ci01_ret_raw))
 assert same_pin(ci01_append["authority"]["actual"],identity(ci01_actual_raw)) and same_pin(ci01_append["authority"]["format_qualification"],identity(ci01_format_raw))
 assert same_pin(ci01_append["old_selected"],identity(ci01_index_raw)) and same_pin(ci01_input["controls"]["cache_pack_index.json"],identity(ci01_index_raw))
 assert same_pin(ci01_append["new_selected"],p["controls"]["cache_pack_index.json"])
 assert ci01_append["selected_counts"]=={"objects":106,"packs":36} and ci01_append["main_counts"]=={"objects":138,"packs":81}
 assert ci01_index["selected_object_count"]==105 and ci01_index["pack_count"]==35
 assert ci01_index["objects"]==phase60_index["objects"]+[phase60_append["object"]] and ci01_index["packs"]==phase60_index["packs"]+[phase60_append["pack"]]
 assert ci01_input["order"]==p["order"] and p["order"][-2:]==[phase59_module,phase57_module]
 assert p["fresh_modules"]==[phase57_module] and p["cache_count"]==len(p["cached_objects"])==106
 assert set(p["cached_objects"])==set(p["order"][:-1]) and phase59_module not in p["fresh_modules"]
 for module in ci01_input["cached_objects"]:
  assert p["cached_objects"][module]==ci01_input["cached_objects"][module] and p["sources"][module]==ci01_input["sources"][module]
 assert p["cached_objects"][phase59_module]==phase59_row["object"]
 assert p["sources"][phase59_module]==dict(ci01_input["sources"][phase59_module],kind="checked_phase59_ci01_dependency")
 assert p["cache_authority"]["checked_phase59_ci01_dependency"]=={"outcome":ci01_authority["outcome"],"retention":ci01_authority["retention"],"actual_binding":ci01_authority["actual_binding"],"format_qualification":ci01_authority["format_qualification"],"cache_append":ci01_authority["cache_append"],"checks":599,"canonical_acceptance":False}
 assert p["parent_actual_authority"]==ci01_authority and same_pin(p["prior_runtime_review"],identity(ci01_peer_raw))
 assert p["global_retained_cache"]=={"objects":138,"packs":81,"authority":ci01_authority["retention"],"cache_index":ci01_authority["global_after"]}
 assert ci01_global["selected_object_count"]==138 and ci01_global["pack_count"]==81 and same_pin(ci01_append["new_main"],identity(ci01_global_raw))
 ci01_global_rows={r["module"]:r for r in ci01_global["objects"]}
 for module in p["cached_objects"]:
  assert same_pin(ci01_global_rows[module]["source"],p["sources"][module]["pin"]) and same_pin(ci01_global_rows[module]["object"],p["cached_objects"][module])
 stage_raw=(bundle/"source_packets/phase57_ci02_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["schema"]=="d64b-phase57-ci02-runtime-stage-v1" and stage["fresh_modules"]==p["fresh_modules"]==[phase57_module]
 assert stage["new_sources"]==p["new_sources"]=={phase57_module:p["source"]}
 assert p["sources"][phase57_module]["imports"]==[phase59_module,"P196.N228ClosingPrefix85.AlignedPortTerminals"]
 assert stage["imports"]=={phase57_module:p["sources"][phase57_module]["imports"]}
 assert stage["audits"]==p["module_audits"] and stage["markers"]==p["module_markers"]
 assert stage["markers"][phase57_module]==["D64B_PHASE57_REPAIR02_SCALARS_COMPLETE","D64B_PHASE57_REPAIR02_LOCAL_COMPLETE","D64B_PHASE57_PHYSICAL_MIDDLE01_COMPLETE"]
 assert stage["diagnostic_markers"]==2 and stage["original_completion_markers"]==1
 assert p["module_original_Q_counts"]=={phase57_module:1} and p["audit_count"]==2 and p["completion_marker_count"]==3 and p["original_Q_endpoint_count"]==1
 assert p["endpoint_categories"]=={"conditional_history_endpoints":0,"generic_First228_interfaces":1,"other_generic_audits":1,"new_constructions":0,"actual196_entries":0}
 assert p["source_proof_changes"]==1 and p["new_mathematical_credit_for_reconstruction"]==0
 repair_raw=(bundle/"source_packets/phase57_repair03.json").read_bytes();exact(repair_raw,stage["source_packet"]);repair=json.loads(repair_raw)
 exact(repair["source"]["body"].encode(),repair["source"]["pin"])
 assert same_pin(repair["source"]["pin"],p["source"]) and repair["all24_declaration_types_preserved"] is True
 assert repair["source_compiled"] is False and repair["kernel_accepted"] is False and repair["prior_compilers_replayed"]==0
 assert repair["blocked02"]["independent_comparison_invocations"]==repair["blocked02"]["source_compiler_invocations"]==0
 phase57_peer_raw=(bundle/"reviews/phase57_repair03.json").read_bytes();exact(phase57_peer_raw,stage["source_peer"]);phase57_peer=json.loads(phase57_peer_raw)
 assert phase57_peer["status"].startswith("PASS") and phase57_peer["checks_passed"]==stage["source_review_checks"] and phase57_peer["checks_failed"]==[]
 assert len(p["source_review_contracts"])==1 and p["source_review_contracts"][0]["module"]==phase57_module
 assert same_pin(resolve(phase57_peer,p["source_review_contracts"][0]["source_selector"]),p["source"])
 assert same_pin(p["current_source_review"],identity(phase57_peer_raw))
 assert stage["accepted_phase59_actual"]==ci01_authority and same_pin(stage["accepted_cache_index"],p["controls"]["cache_pack_index.json"])
 assert stage["required_parent_count"]==102 and stage["selected_source_count"]==103
 assert len(stage["required_parent_modules"])==len(set(stage["required_parent_modules"]))==102
 assert set(stage["required_parent_modules"])==set(p["selected_modules"])-{phase57_module}
 assert stage["selected_modules"]==p["selected_modules"] and stage["cached_extra_modules"]==p["cache_only_modules"]
 assert stage["retained_cache_objects"]==106 and stage["retained_cache_packs"]==36
 assert stage["primary_pack_references"]==31 and stage["physical_pack_containers"]==32
 assert len(stage["required_primary_pack_ids"])==31 and len(stage["required_physical_pack_ids"])==32
 assert stage["conditional_W_equals_U"] is True and stage["First228_witness"] is False and stage["global_exclusion"] is False
 # Current CI03 failure, exact source repair and unchanged-cache authority.
 p=phase57_ci03_p
 ci02_authority=p["phase57_ci02_authority"]
 ci02_records={}
 for label,name in (("input","ci_input.json"),("runtime_packet","runtime_packet.json"),("tree_index","tree_index.json"),("runtime_peer","runtime_peer.json"),("actual_binding","actual_binding.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("global_after","current_global_snapshot.json")):
  data=(bundle/"history/phase57_ci02"/name).read_bytes();exact(data,ci02_authority[label]);ci02_records[label]=(data,json.loads(data))
 ci02_input_raw,ci02_input=ci02_records["input"]
 ci02_peer_raw,ci02_peer=ci02_records["runtime_peer"]
 ci02_actual_raw,ci02_actual=ci02_records["actual_binding"]
 ci02_out_raw,ci02_out=ci02_records["outcome"]
 ci02_ret_raw,ci02_ret=ci02_records["retention"]
 ci02_global_raw,ci02_global=ci02_records["global_after"]
 assert ci02_input_raw==prior_phase57_ci02_raw and ci02_input==phase57_ci02_p
 assert ci02_peer["status"]=="PASS_INDEPENDENT_RUNTIME_REVIEW" and ci02_peer["checks_passed"]==6277 and ci02_peer["checks_failed"]==[]
 assert same_pin(ci02_peer["input"],identity(ci02_input_raw)) and same_pin(ci02_peer["FINAL"],ci02_authority["runtime_packet"])
 assert same_pin(ci02_peer["tree_index"],ci02_authority["tree_index"])
 assert ci02_out["status"]=="FAILED_SOURCE_EXCLUDED_CACHE_UNCHANGED"
 assert ci02_actual["status"]=="PASS" and ci02_actual["checks_passed"]==572 and ci02_actual["checks_failed"]==[]
 assert ci02_actual["comparison_invocations"]==ci02_out["actual_comparison_invocations"]==1 and ci02_out["actual_checks"]==ci02_authority["checks"]==572
 assert same_pin(ci02_out["actual_result"],identity(ci02_actual_raw)) and same_pin(ci02_ret["actual"],identity(ci02_actual_raw))
 assert same_pin(ci02_ret["outcome"],identity(ci02_out_raw))
 assert ci02_out["candidate"]==ci02_actual["candidate"]==p["proposed_base"]["commit"]=="1265d70941a46e07b5014a37a3eec16b90ffdc9d"
 assert ci02_out["tree"]==p["proposed_base"]["tree"]=="5dd2cda1e8a0a24974245902ab922a97b532ae74"
 assert ci02_out["run_id"]==ci02_actual["run_id"]==52238808179 and ci02_out["job_id"]==ci02_actual["job_id"]==161543295470
 assert ci02_out["run_conclusion"]=="failure" and ci02_out["original_requests"]==ci02_ret["original_requests"]==1
 assert ci02_out["original_status"]=="CONSUMED_ONCE_NO_REFETCH" and ci02_ret["original_no_refetch"] is True and ci02_ret["prior_run_no_retry"] is True
 assert ci02_actual["accepted"]==ci02_out["accepted"]==[] and ci02_actual["unattempted"]==[]
 assert ci02_actual["failed"]==ci02_out["failed"] and len(ci02_out["failed"])==1
 assert ci02_actual["cached_dependencies"]==ci02_out["cached_dependencies"]==106 and ci02_out["opaque_packs"]==36
 assert ci02_actual["actual_compiler_invocations"]==ci02_out["actual_compiler_invocations"]==1
 assert ci02_actual["qualified_audits"]==ci02_actual["completion_markers"]==ci02_actual["original_Q_endpoints"]==0
 assert ci02_out["dependency_rebuilds"]==ci02_out["successful_objects"]==ci02_out["quarantined_objects"]==0
 assert ci02_out["failed_source_has_object"] is False and ci02_ret["new_objects"]==ci02_ret["new_packs"]==[]
 ci02_failure=ci02_out["failed"][0]
 assert ci02_failure["module"]==phase57_module and ci02_failure["returncode"]==1 and 0<ci02_failure["seconds"]<1200
 assert "object" not in ci02_failure and same_pin(ci02_failure["source"],ci02_input["sources"][phase57_module]["pin"])
 assert same_pin(ci02_failure["source"],ci02_ret["failed_source"]) and same_pin(ci02_failure["log"],ci02_ret["failed_log"])
 exact((bundle/"history/phase57_ci02/source_phase57_failed.lean.txt").read_bytes(),ci02_failure["source"])
 exact((bundle/"history/phase57_ci02/failed_compiler_log.txt").read_bytes(),ci02_failure["log"])
 assert same_pin(ci02_out["original"],ci02_ret["original"]) and same_pin(ci02_out["original"],ci02_authority["original_consumed"])
 assert same_pin(ci02_out["manifest"],ci02_ret["manifest"]) and same_pin(ci02_out["records"],ci02_ret["records"])
 assert same_pin(ci02_out["selected_cache_unchanged"],ci02_ret["selected_before"]) and same_pin(ci02_ret["selected_before"],ci02_ret["selected_after"])
 assert same_pin(ci02_ret["selected_after"],p["controls"]["cache_pack_index.json"]) and same_pin(ci02_input["controls"]["cache_pack_index.json"],p["controls"]["cache_pack_index.json"])
 assert ci02_ret["selected_counts"]=={"objects":106,"packs":36}
 assert same_pin(ci02_out["main_cache_unchanged"],identity(ci02_global_raw)) and same_pin(ci02_ret["main_before"],identity(ci02_global_raw)) and same_pin(ci02_ret["main_after"],identity(ci02_global_raw))
 assert ci02_global["selected_object_count"]==140 and ci02_global["pack_count"]==84
 assert p["global_retained_cache"]=={"objects":140,"packs":84,"authority":ci02_authority["retention"],"cache_index":ci02_authority["global_after"]}
 assert p["order"]==ci02_input["order"] and p["cached_objects"]==ci02_input["cached_objects"]
 assert p["fresh_modules"]==ci02_input["fresh_modules"]==[phase57_module] and p["cache_count"]==106
 for module in p["cached_objects"]:
  assert p["sources"][module]==ci02_input["sources"][module]
 ci02_global_rows={r["module"]:r for r in ci02_global["objects"]}
 for module in p["cached_objects"]:
  assert same_pin(ci02_global_rows[module]["source"],p["sources"][module]["pin"]) and same_pin(ci02_global_rows[module]["object"],p["cached_objects"][module])
 assert p["parent_actual_authority"]==ci02_authority and same_pin(p["prior_runtime_review"],identity(ci02_peer_raw))
 assert p["phase5957_ci01_authority"]==ci02_input["phase5957_ci01_authority"] and p["cache_authority"]==ci02_input["cache_authority"]
 stage_raw=(bundle/"source_packets/phase57_ci03_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["schema"]=="d64b-phase57-ci03-runtime-stage-v1" and stage["fresh_modules"]==p["fresh_modules"]
 assert stage["new_sources"]==p["new_sources"]=={phase57_module:p["source"]}
 assert stage["audits"]==p["module_audits"]==ci02_input["module_audits"] and stage["markers"]==p["module_markers"]==ci02_input["module_markers"]
 assert p["audit_count"]==2 and p["completion_marker_count"]==3 and p["original_Q_endpoint_count"]==1
 assert p["diagnostic_marker_count"]==stage["diagnostic_markers"]==2 and stage["original_completion_markers"]==1
 repair_raw=(bundle/"source_packets/phase57_repair04.json").read_bytes();exact(repair_raw,stage["source_packet"]);repair=json.loads(repair_raw)
 exact(repair["source"]["body"].encode(),repair["source"]["pin"])
 assert same_pin(repair["source"]["pin"],p["source"]) and same_pin(ci02_out["source04"],p["source"])
 assert repair["source_compiler_invocations"]==repair["ref_actions"]==repair["original_requests"]==0
 phase57_peer_raw=(bundle/"reviews/phase57_repair04.json").read_bytes();exact(phase57_peer_raw,stage["source_peer"]);phase57_peer=json.loads(phase57_peer_raw)
 assert phase57_peer["status"].startswith("PASS") and phase57_peer["source_review_passed"] is True and phase57_peer["independent_source_review_passed"] is True
 assert phase57_peer["checks_passed"]==stage["source_review_checks"]==177 and phase57_peer["checks_failed"]==[]
 assert same_pin(phase57_peer["source_packet"],identity(repair_raw)) and same_pin(phase57_peer["source"],p["source"])
 assert same_pin(phase57_peer["previous_source"],ci02_failure["source"])
 assert phase57_peer["qualified_audits"]==p["module_audits"][phase57_module] and phase57_peer["completion_markers"]==p["module_markers"][phase57_module]
 assert phase57_peer["source_compiled"] is False and phase57_peer["kernel_accepted"] is False
 assert len(p["source_review_contracts"])==1 and p["source_review_contracts"][0]["module"]==phase57_module
 assert same_pin(resolve(phase57_peer,p["source_review_contracts"][0]["source_selector"]),p["source"]) and same_pin(p["current_source_review"],identity(phase57_peer_raw))
 assert stage["accepted_phase59_actual"]==ci01_authority and same_pin(stage["accepted_cache_index"],p["controls"]["cache_pack_index.json"])
 assert stage["required_parent_count"]==102 and stage["selected_source_count"]==103
 assert stage["required_parent_modules"]==json.loads((bundle/"source_packets/phase57_ci02_stage.json").read_bytes())["required_parent_modules"]
 assert stage["selected_modules"]==p["selected_modules"]==ci02_input["selected_modules"] and stage["cached_extra_modules"]==p["cache_only_modules"]==ci02_input["cache_only_modules"]
 assert stage["retained_cache_objects"]==106 and stage["retained_cache_packs"]==36 and stage["conditional_W_equals_U"] is True
 assert stage["First228_witness"] is False and stage["global_exclusion"] is False
 # Current CI04 failure, exact source repair and unchanged-cache authority.
 p=phase57_ci04_p
 ci03_authority=p["phase57_ci03_authority"]
 ci03_records={}
 for label,name in (("input","ci_input.json"),("runtime_packet","runtime_packet.json"),("tree_index","tree_index.json"),("runtime_peer","runtime_peer.json"),("actual_binding","actual_binding.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("global_after","current_global_snapshot.json")):
  data=(bundle/"history/phase57_ci03"/name).read_bytes();exact(data,ci03_authority[label]);ci03_records[label]=(data,json.loads(data))
 ci03_input_raw,ci03_input=ci03_records["input"]
 ci03_peer_raw,ci03_peer=ci03_records["runtime_peer"]
 ci03_actual_raw,ci03_actual=ci03_records["actual_binding"]
 ci03_out_raw,ci03_out=ci03_records["outcome"]
 ci03_ret_raw,ci03_ret=ci03_records["retention"]
 ci03_global_raw,ci03_global=ci03_records["global_after"]
 assert ci03_input_raw==prior_phase57_ci03_raw and ci03_input==phase57_ci03_p
 assert ci03_peer["status"]=="PASS_INDEPENDENT_RUNTIME_REVIEW" and ci03_peer["checks_passed"]==2793 and ci03_peer["checks_failed"]==[]
 assert same_pin(ci03_peer["input"],identity(ci03_input_raw)) and same_pin(ci03_peer["FINAL"],ci03_authority["runtime_packet"])
 assert same_pin(ci03_peer["tree_index"],ci03_authority["tree_index"])
 assert ci03_out["status"]=="FAILED_SOURCE_EXCLUDED_CACHE_UNCHANGED"
 assert ci03_actual["status"]=="PASS" and ci03_actual["checks_passed"]==572 and ci03_actual["checks_failed"]==[]
 assert ci03_actual["comparison_invocations"]==ci03_out["actual_comparison_invocations"]==1 and ci03_out["actual_checks"]==ci03_authority["checks"]==572
 assert same_pin(ci03_out["actual_result"],identity(ci03_actual_raw)) and same_pin(ci03_ret["actual"],identity(ci03_actual_raw))
 assert same_pin(ci03_ret["outcome"],identity(ci03_out_raw))
 assert ci03_out["candidate"]==ci03_actual["candidate"]==p["proposed_base"]["commit"]=="5e33493eaf0f4b3f0f01c4d77381162621cf2941"
 assert ci03_out["tree"]==p["proposed_base"]["tree"]=="ad9143b30cec02df5fb2e4ac90466917c7b8397f"
 assert ci03_out["run_id"]==ci03_actual["run_id"]==52244167537 and ci03_out["job_id"]==ci03_actual["job_id"]==161560257528
 assert ci03_out["run_conclusion"]=="failure" and ci03_out["original_requests"]==ci03_ret["original_requests"]==1
 assert ci03_out["original_status"]=="CONSUMED_ONCE_NO_REFETCH" and ci03_ret["original_no_refetch"] is True and ci03_ret["prior_run_no_retry"] is True
 assert ci03_actual["accepted"]==ci03_out["accepted"]==[] and ci03_actual["unattempted"]==[]
 assert ci03_actual["failed"]==ci03_out["failed"] and len(ci03_out["failed"])==1
 assert ci03_actual["cached_dependencies"]==ci03_out["cached_dependencies"]==106 and ci03_out["opaque_packs"]==36
 assert ci03_actual["actual_compiler_invocations"]==ci03_out["actual_compiler_invocations"]==1
 assert ci03_actual["qualified_audits"]==ci03_actual["completion_markers"]==ci03_actual["original_Q_endpoints"]==0
 assert ci03_out["dependency_rebuilds"]==ci03_out["successful_objects"]==ci03_out["quarantined_objects"]==0
 assert ci03_out["failed_source_has_object"] is False and ci03_ret["new_objects"]==ci03_ret["new_packs"]==[]
 ci03_failure=ci03_out["failed"][0]
 assert ci03_failure["module"]==phase57_module and ci03_failure["returncode"]==1 and 0<ci03_failure["seconds"]<1200
 assert "object" not in ci03_failure and same_pin(ci03_failure["source"],ci03_input["sources"][phase57_module]["pin"])
 assert same_pin(ci03_failure["source"],ci03_ret["failed_source"]) and same_pin(ci03_failure["log"],ci03_ret["failed_log"])
 exact((bundle/"history/phase57_ci03/source_phase57_failed.lean.txt").read_bytes(),ci03_failure["source"])
 exact((bundle/"history/phase57_ci03/failed_compiler_log.txt").read_bytes(),ci03_failure["log"])
 assert same_pin(ci03_out["original"],ci03_ret["original"]) and same_pin(ci03_out["original"],ci03_authority["original_consumed"])
 assert same_pin(ci03_out["manifest"],ci03_ret["manifest"]) and same_pin(ci03_out["records"],ci03_ret["records"])
 assert same_pin(ci03_out["selected_cache_unchanged"],ci03_ret["selected_before"]) and same_pin(ci03_ret["selected_before"],ci03_ret["selected_after"])
 assert same_pin(ci03_ret["selected_after"],p["controls"]["cache_pack_index.json"]) and same_pin(ci03_input["controls"]["cache_pack_index.json"],p["controls"]["cache_pack_index.json"])
 assert ci03_ret["selected_counts"]=={"objects":106,"packs":36}
 assert same_pin(ci03_out["main_cache_unchanged"],identity(ci03_global_raw)) and same_pin(ci03_ret["main_before"],identity(ci03_global_raw)) and same_pin(ci03_ret["main_after"],identity(ci03_global_raw))
 assert ci03_global["selected_object_count"]==140 and ci03_global["pack_count"]==84
 assert p["global_retained_cache"]=={"objects":140,"packs":84,"authority":ci03_authority["retention"],"cache_index":ci03_authority["global_after"]}
 assert p["order"]==ci03_input["order"] and p["cached_objects"]==ci03_input["cached_objects"]
 assert p["fresh_modules"]==ci03_input["fresh_modules"]==[phase57_module] and p["cache_count"]==106
 for module in p["cached_objects"]:
  assert p["sources"][module]==ci03_input["sources"][module]
 ci03_global_rows={r["module"]:r for r in ci03_global["objects"]}
 for module in p["cached_objects"]:
  assert same_pin(ci03_global_rows[module]["source"],p["sources"][module]["pin"]) and same_pin(ci03_global_rows[module]["object"],p["cached_objects"][module])
 assert p["parent_actual_authority"]==ci03_authority and same_pin(p["prior_runtime_review"],identity(ci03_peer_raw))
 assert p["phase5957_ci01_authority"]==ci03_input["phase5957_ci01_authority"] and p["cache_authority"]==ci03_input["cache_authority"]
 stage_raw=(bundle/"source_packets/phase57_ci04_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["schema"]=="d64b-phase57-ci04-runtime-stage-v1" and stage["fresh_modules"]==p["fresh_modules"]
 assert stage["new_sources"]==p["new_sources"]=={phase57_module:p["source"]}
 assert stage["audits"]==p["module_audits"]==ci03_input["module_audits"] and stage["markers"]==p["module_markers"]==ci03_input["module_markers"]
 assert p["audit_count"]==2 and p["completion_marker_count"]==3 and p["original_Q_endpoint_count"]==1
 assert p["diagnostic_marker_count"]==stage["diagnostic_markers"]==2 and stage["original_completion_markers"]==1
 repair_raw=(bundle/"source_packets/phase57_repair05.json").read_bytes();exact(repair_raw,stage["source_packet"]);repair=json.loads(repair_raw)
 exact(repair["source"]["body"].encode(),repair["source"]["pin"])
 assert same_pin(repair["source"]["pin"],p["source"]) and same_pin(ci03_out["source05"],p["source"])
 assert repair["source_compiled"] is False and repair["kernel_accepted"] is False and repair["prior_comparison_replays"]==0
 assert repair["original_consumed"]==1 and repair["all_declaration_headers_unchanged"] is True
 phase57_peer_raw=(bundle/"reviews/phase57_repair05.json").read_bytes();exact(phase57_peer_raw,stage["source_peer"]);phase57_peer=json.loads(phase57_peer_raw)
 assert phase57_peer["status"].startswith("PASS") and phase57_peer["source_review_passed"] is True and phase57_peer["independent_source_review_passed"] is True
 assert phase57_peer["checks_passed"]==stage["source_review_checks"]==216 and phase57_peer["checks_failed"]==0
 assert same_pin(phase57_peer["source_packet"],identity(repair_raw)) and same_pin(phase57_peer["source"],p["source"])
 assert same_pin(phase57_peer["previous_source"],ci03_failure["source"])
 assert phase57_peer["qualified_audits"]==p["module_audits"][phase57_module] and phase57_peer["completion_markers"]==p["module_markers"][phase57_module]
 assert phase57_peer["source_compiled"] is False and phase57_peer["kernel_accepted"] is False
 assert len(p["source_review_contracts"])==1 and p["source_review_contracts"][0]["module"]==phase57_module
 assert same_pin(resolve(phase57_peer,p["source_review_contracts"][0]["source_selector"]),p["source"]) and same_pin(p["current_source_review"],identity(phase57_peer_raw))
 assert stage["accepted_phase59_actual"]==ci01_authority and same_pin(stage["accepted_cache_index"],p["controls"]["cache_pack_index.json"])
 assert stage["required_parent_count"]==102 and stage["selected_source_count"]==103
 assert stage["required_parent_modules"]==json.loads((bundle/"source_packets/phase57_ci03_stage.json").read_bytes())["required_parent_modules"]
 assert stage["selected_modules"]==p["selected_modules"]==ci03_input["selected_modules"] and stage["cached_extra_modules"]==p["cache_only_modules"]==ci03_input["cache_only_modules"]
 assert stage["retained_cache_objects"]==106 and stage["retained_cache_packs"]==36 and stage["conditional_W_equals_U"] is True
 assert stage["First228_witness"] is False and stage["global_exclusion"] is False
 catalog148_raw=(bundle/"history/phase57_ci03/workflow_catalog148.json").read_bytes();exact(catalog148_raw,ci03_authority["workflow_catalog"]);catalog148=json.loads(catalog148_raw)
 assert len(catalog148)==148 and ci03_out["workflow_count"]==ci03_authority["workflow_count"]==148
 assert same_pin(ci03_out["workflow_catalog"],identity(catalog148_raw)) and p["inherited_workflow_catalog"]==ci03_authority["workflow_catalog"]
 # Restore the current batch only after the inherited historical validator.
 p=batch_p
 batch_ci01_raw=(bundle/"history/batch16_ci01/input.json").read_bytes();exact(batch_ci01_raw,p["batch_ci01_authority"]["input"])
 batch_ci01_input=json.loads(batch_ci01_raw)
 batch_authority=p["phase57_ci04_authority"]
 batch_documents={}
 for filename,key in (("runtime_packet","runtime_packet"),("tree_index","tree_index"),("owner_review","owner_review"),("independent_runtime_review","runtime_peer"),("actual_binding","actual"),("actual_outcome","outcome"),("actual_retention","retention"),("cache_append","append"),("selected_cache_index","selected_after"),("global_snapshot","global_after"),("workflow_catalog","workflow_catalog"),("root_release","root_release"),("carry_unknown","carry_unknown")):
  b=(bundle/("history/phase57_ci04/"+filename+".json")).read_bytes()
  exact(b,batch_authority[key]);batch_documents[filename]=json.loads(b)
 batch_actual=batch_documents["actual_binding"];batch_out=batch_documents["actual_outcome"]
 batch_ret=batch_documents["actual_retention"];batch_append=batch_documents["cache_append"]
 batch_selected=batch_documents["selected_cache_index"];batch_global=batch_documents["global_snapshot"]
 batch_peer=batch_documents["independent_runtime_review"];batch_release=batch_documents["root_release"]
 stage_raw=(bundle/"history/batch16_ci02/stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["schema"]=="d64b-batch16-current-runtime-stage-v1" and stage["accepted_phase57"]==batch_authority
 assert len(stage["parent_selector_guards"])==49
 for guard in stage["parent_selector_guards"]:
  filename=guard["file"]
  assert filename.startswith("history/phase57_ci04/") and filename.endswith(".json")
  label=filename[len("history/phase57_ci04/"):-5]
  assert resolve(batch_documents[label],guard["selector"])==guard["expected"],("current parent selector",label,guard["selector"])
 assert batch_peer["independent_runtime_review_passed"] is True and batch_peer["checks_passed"]==2458 and batch_peer["checks_failed"]==[]
 assert same_pin(batch_peer["input"],identity(batch_ci04_raw))
 assert batch_release["execution_authorized"] is True and same_pin(batch_release["input"],identity(batch_ci04_raw))
 assert same_pin(batch_release["independent_runtime_review"],batch_authority["runtime_peer"])
 assert batch_out["candidate"]==batch_actual["candidate"]==batch_authority["candidate"]==batch_ci01_input["proposed_base"]["commit"]
 assert batch_out["tree"]==batch_authority["tree"]==batch_ci01_input["proposed_base"]["tree"]
 assert batch_out["sole_parent"]==batch_ci04_input["proposed_base"]["commit"]==batch_release["sole_parent"]
 assert batch_out["run_id"]==batch_actual["run_id"]==batch_authority["run_id"]==52251668510
 assert batch_out["job_id"]==batch_actual["job_id"]==batch_authority["job_id"]==161584149386
 assert same_pin(batch_ret["outcome"],batch_authority["outcome"]) and same_pin(batch_ret["actual"],batch_authority["actual"])
 assert batch_out["accepted"]==batch_actual["accepted"] and len(batch_actual["accepted"])==1
 batch_accepted=batch_actual["accepted"][0];batch_module="P196.N228ClosingPrefix85.Phase57PhysicalMiddle"
 assert batch_accepted["module"]==batch_module and same_pin(batch_accepted["source"],batch_ci04_input["source"])
 assert same_pin(batch_accepted["source"],p["sources"][batch_module]["pin"]) and same_pin(batch_accepted["object"],p["cached_objects"][batch_module])
 assert batch_accepted["audits"]==batch_ci04_input["module_audits"][batch_module] and batch_accepted["markers"]==batch_ci04_input["module_markers"][batch_module]
 assert batch_ret["accepted_source"]==batch_accepted["source"] and batch_ret["accepted_object"]==batch_accepted["object"]
 assert batch_ret["object_descriptor"]==batch_append["new_objects"][0]==batch_authority["accepted_row"]
 assert batch_ret["physical_container"]==batch_append["new_packs"][0]==batch_authority["physical_container"]
 assert len(batch_append["new_objects"])==len(batch_append["new_packs"])==1
 assert same_pin(batch_append["new_selected"],batch_authority["selected_after"]) and same_pin(batch_append["new_main"],batch_authority["global_after"])
 assert same_pin(batch_append["old_selected"],batch_authority["selected_before"]) and same_pin(batch_append["old_main"],batch_authority["global_before"])
 assert batch_append["old_rows_preserved"] is True and batch_append["opaque_reads"]==batch_append["dependency_recompiles"]==0
 prior_selected_raw=(bundle/"history/batch_inputs/phase57_baseline_cache.json").read_bytes();exact(prior_selected_raw,batch_authority["selected_before"]);prior_selected=json.loads(prior_selected_raw)
 prior_global_raw=(bundle/"history/batch_inputs/main140.json").read_bytes();exact(prior_global_raw,batch_authority["global_before"]);prior_global=json.loads(prior_global_raw)
 assert prior_selected["selected_object_count"]==106 and prior_selected["pack_count"]==36
 assert batch_selected["selected_object_count"]==107 and batch_selected["pack_count"]==37
 assert batch_selected["objects"]==prior_selected["objects"]+batch_append["new_objects"] and batch_selected["packs"]==prior_selected["packs"]+batch_append["new_packs"]
 assert prior_global["selected_object_count"]==140 and prior_global["pack_count"]==84
 assert batch_global["selected_object_count"]==141 and batch_global["pack_count"]==85
 assert batch_global["objects"]==prior_global["objects"]+batch_append["new_objects"] and batch_global["packs"]==prior_global["packs"]+batch_append["new_packs"]
 assert same_pin(batch_authority["source"],batch_accepted["source"]) and same_pin(batch_authority["object"],batch_accepted["object"])
 assert batch_module not in p["fresh_modules"] and batch_module in p["cached_objects"]
 assert len(batch_documents["workflow_catalog"])==batch_authority["workflow_count"]==batch_ci01_input["inherited_workflow_count"]==149
 assert same_pin(batch_ci01_input["inherited_workflow_catalog"],batch_authority["workflow_catalog"])
 assert same_pin(p["global_retained_cache"]["cache_index"],batch_authority["global_after"])
 assert p["global_retained_cache"]["objects"]==141 and p["global_retained_cache"]["packs"]==85
 assert stage["counts"]=={"inventory":143,"cached":127,"physical_packs":63,"primary_packs":53,"selected":139,"selected_checked":123,"required_primary":49,"required_physical":59,"fresh":16,"audits":32,"markers":16,"original_Q":16}
 assert stage["fresh_modules"]==p["fresh_modules"] and stage["new_sources"]==p["new_sources"]
 assert stage["audits"]==p["module_audits"] and stage["markers"]==p["module_markers"]
 assert {m:len(v) for m,v in stage["original_Q"].items()}==p["module_original_Q_counts"]
 assert p["audit_count"]==32 and p["completion_marker_count"]==16 and p["original_Q_endpoint_count"]==16
 assert p["workflow_limits"]["compiler_step_minutes"]==335 and p["workflow_limits"]["job_minutes"]==355
 assert stage["source_proof_edits"]==0 and stage["source_review_replays"]==0 and stage["canonical_acceptance"] is False
 assert stage["First228_witness"] is False and stage["global_exclusion"] is False and stage["execution_authorized"] is False
 assert len(p["source_review_contracts"])==16 and [c["module"] for c in p["source_review_contracts"]]==p["fresh_modules"]
 for c in p["source_review_contracts"]:
  m=c["module"]
  assert same_pin(c["pin"],stage["source_peers"][m]) and same_pin(c["source_packet"],stage["source_packets"][m])
  assert c["source_review_checks_reused"]==stage["source_checks_reused"][m]
 # Bind the sole failed fixed16 parent separately from the successful cache ancestor.
 ci01a=p["batch_ci01_authority"];ci01_docs={}
 for filename,key in (("runtime_packet","runtime_packet"),("input","input"),("tree_index","tree_index"),("owner_review","owner_review"),("runtime_peer","runtime_peer"),("root_release","root_release"),("actual_binding","actual"),("actual_outcome","outcome"),("actual_retention","retention"),("workflow_catalog","workflow_catalog")):
  b=(bundle/("history/batch16_ci01/"+filename+".json")).read_bytes();exact(b,ci01a[key]);ci01_docs[filename]=json.loads(b)
 trace_raw=(bundle/"source_packets/batch_ci01_selector_trace.json").read_bytes();exact(trace_raw,p["batch_ci01_selector_trace"]);trace=json.loads(trace_raw)
 assert trace["guard_count"]==len(trace["guards"])==92
 for guard in trace["guards"]:
  filename=guard["file"];assert filename.startswith("history/batch16_ci01/") and filename.endswith(".json")
  label=filename[len("history/batch16_ci01/"):-5]
  assert resolve(ci01_docs[label],guard["selector"])==guard["expected"],("CI01 failure selector",label,guard["selector"])
 ci01_actual=ci01_docs["actual_binding"];ci01_out=ci01_docs["actual_outcome"];ci01_ret=ci01_docs["actual_retention"];ci01_peer=ci01_docs["runtime_peer"]
 assert ci01_actual["status"]=="PASS" and ci01_actual["checks_passed"]==692 and ci01_actual["checks_failed"]==[]
 assert ci01_out["candidate"]==ci01_actual["candidate"]==ci01a["candidate"]==p["proposed_base"]["commit"]
 assert ci01_out["tree"]==ci01a["tree"]==p["proposed_base"]["tree"]
 assert ci01_out["sole_parent"]==batch_ci01_input["proposed_base"]["commit"]==batch_authority["candidate"]
 assert ci01_out["run_id"]==ci01_actual["run_id"]==ci01a["run_id"]==52259791702
 assert ci01_out["job_id"]==ci01_actual["job_id"]==ci01a["job_id"]==161610556470
 assert same_pin(ci01_out["input"],identity(batch_ci01_raw)) and same_pin(ci01_out["actual"],ci01a["actual"])
 assert same_pin(ci01_ret["outcome"],ci01a["outcome"]) and same_pin(ci01_ret["actual"],ci01a["actual"])
 assert ci01_peer["independent_runtime_review_passed"] is True and ci01_peer["checks_passed"]==6861 and ci01_peer["checks_failed"]==[]
 assert same_pin(ci01_peer["input"],identity(batch_ci01_raw)) and same_pin(ci01_peer["tree_index"],ci01a["tree_index"])
 assert ci01_out["accepted"]==ci01_actual["accepted"]==[] and ci01_ret["accepted_source_results"]==[]
 assert ci01_out["accepted_objects"]==ci01_out["accepted_audits"]==ci01_out["accepted_original_Q_endpoints"]==ci01_out["new_packs"]==0
 assert ci01_ret["new_objects"]==ci01_ret["new_containers"]==0 and ci01_ret["failed_placeholders_rejected"] is True
 assert ci01_out["unattempted"]==ci01_actual["unattempted"]==p["fresh_modules"][1:] and len(ci01_out["failed"])==1
 first_module=p["fresh_modules"][0];failed=ci01_out["failed"][0]
 assert first_module=="P196.N228ClosingPrefix85.Phase55PhysicalMiddle" and failed["module"]==first_module and failed["returncode"]==1
 assert same_pin(failed["source"],batch_ci01_input["new_sources"][first_module]) and same_pin(failed["source"],ci01a["failed_source"])
 assert p["order"]==batch_ci01_input["order"] and p["fresh_modules"]==batch_ci01_input["fresh_modules"]
 assert p["cached_objects"]==batch_ci01_input["cached_objects"] and p["cache_authority"]==batch_ci01_input["cache_authority"]
 assert p["limits"]==batch_ci01_input["limits"] and p["workflow_limits"]==batch_ci01_input["workflow_limits"]
 assert p["module_audits"]==batch_ci01_input["module_audits"] and p["module_markers"]==batch_ci01_input["module_markers"]
 assert p["module_original_Q_counts"]==batch_ci01_input["module_original_Q_counts"]
 for module in p["order"]:
  if module!=first_module:assert p["sources"][module]==batch_ci01_input["sources"][module]
 assert p["sources"][first_module]["imports"]==batch_ci01_input["sources"][first_module]["imports"]
 assert p["source_review_contracts"][1:]==batch_ci01_input["source_review_contracts"][1:]
 assert same_pin(p["controls"]["cache_pack_index.json"],batch_ci01_input["controls"]["cache_pack_index.json"])
 assert same_pin(ci01_out["selected_cache"],p["controls"]["cache_pack_index.json"]) and ci01_out["selected_objects"]==127 and ci01_out["selected_packs"]==63
 assert same_pin(ci01_ret["selected_before"],ci01_ret["selected_after"]) and same_pin(ci01_ret["selected_after"],ci01_out["selected_cache"])
 assert same_pin(ci01_out["current_main"],p["global_retained_cache"]["cache_index"]) and ci01_ret["main_before"]==ci01_ret["main_after"]==ci01_out["current_main"]
 assert ci01_ret["original_consumed_once"] is True and ci01_out["original_requests"]==1 and ci01_out["original_replays"]==0
 assert ci01_ret["object_pack_reads"]==ci01_ret["dependency_rebuilds"]==ci01_ret["original_replays"]==ci01_ret["compiler_replays"]==0
 repair_raw=(bundle/"source_packets/batch/Phase55PhysicalMiddle.json").read_bytes();exact(repair_raw,p["source_review_contracts"][0]["source_packet"]);repair=json.loads(repair_raw)
 assert same_pin(repair["source"],p["new_sources"][first_module]) and same_pin(repair["before_source"],failed["source"])
 assert repair["qualified_audits"]==p["module_audits"][first_module] and repair["markers"]==p["module_markers"][first_module]
 assert repair["source_compiled"] is False and repair["kernel_accepted"] is False and repair["imports"]==p["sources"][first_module]["imports"]
 assert len(repair["complete_declarations"])==22
 assert p["reviewed_source_repair_sites"]==2 and p["runtime_author_source_edits"]==0
 assert len(ci01_docs["workflow_catalog"])==ci01a["workflow_count"]==p["inherited_workflow_count"]==150
 assert same_pin(p["inherited_workflow_catalog"],ci01a["workflow_catalog"])
 assert p["parent_actual_authority"]==ci01a and same_pin(p["prior_runtime_review"],ci01a["runtime_peer"])
 # Restore the fixed15 input only after the unchanged historical validation.
 p=current_batch15_p
 ci02a=p["batch_ci02_authority"];ci02_docs={}
 for filename,key in (("runtime_packet","runtime_packet"),("input","input"),("tree_index","tree_index"),("owner_review","owner_review"),("runtime_peer","runtime_peer"),("actual_binding","actual"),("actual_outcome","outcome"),("actual_retention","retention"),("cache_append","append"),("selected_cache_before","selected_before"),("selected_cache_after","selected_after"),("global_snapshot_after","global_after"),("workflow_catalog","workflow_catalog"),("stage","prior_stage")):
  b=(bundle/("history/batch16_ci02/"+filename+".json")).read_bytes();exact(b,ci02a[key]);ci02_docs[filename]=json.loads(b)
 trace_raw=(bundle/"source_packets/batch_ci02_selector_trace.json").read_bytes();exact(trace_raw,p["batch_ci02_selector_trace"]);trace=json.loads(trace_raw)
 assert trace["case_id"]==p["case_id"] and trace["guard_count"]==len(trace["guards"])==94
 for guard in trace["guards"]:
  filename=guard["file"];assert filename.startswith("history/batch16_ci02/") and filename.endswith(".json")
  label=filename[len("history/batch16_ci02/"):-5]
  assert resolve(ci02_docs[label],guard["selector"])==guard["expected"],("CI02 partial-success selector",label,guard["selector"])
 ci02_actual=ci02_docs["actual_binding"];ci02_out=ci02_docs["actual_outcome"];ci02_ret=ci02_docs["actual_retention"]
 ci02_append=ci02_docs["cache_append"];ci02_peer=ci02_docs["runtime_peer"]
 ci02_cache_before=ci02_docs["selected_cache_before"];ci02_cache_after=ci02_docs["selected_cache_after"];ci02_global_after=ci02_docs["global_snapshot_after"]
 assert ci02_actual["status"]=="PASS" and ci02_actual["checks_passed"]==706 and ci02_actual["checks_failed"]==[]
 assert ci02_out["actual_checks"]==706 and same_pin(ci02_out["actual_comparison"],ci02a["actual"])
 assert ci02_out["candidate"]==ci02_actual["candidate"]==ci02a["candidate"]==p["proposed_base"]["commit"]
 assert ci02a["tree"]==p["proposed_base"]["tree"]
 assert ci02_out["run_id"]==ci02_actual["run_id"]==ci02a["run_id"]==52266499378
 assert ci02_out["job_id"]==ci02_actual["job_id"]==ci02a["job_id"]==161632733793
 assert ci02_peer["independent_runtime_review_passed"] is True and ci02_peer["checks_passed"]==2754 and ci02_peer["checks_failed"]==[]
 assert same_pin(ci02_peer["input"],identity(prior_batch_ci02_raw)) and same_pin(ci02_peer["tree_index"],ci02a["tree_index"])
 assert same_pin(ci02_ret["outcome"],ci02a["outcome"]) and same_pin(ci02_ret["actual"],ci02a["actual"])
 assert ci02_out["accepted"]==ci02_actual["accepted"] and len(ci02_out["accepted"])==1
 accepted55=ci02_out["accepted"][0];module55="P196.N228ClosingPrefix85.Phase55PhysicalMiddle"
 assert accepted55["module"]==module55 and same_pin(accepted55["source"],prior_batch_ci02["new_sources"][module55])
 assert same_pin(accepted55["source"],p["sources"][module55]["pin"]) and same_pin(accepted55["object"],p["cached_objects"][module55])
 assert accepted55==ci02_ret["successful_module"]==ci02a["accepted"]
 assert accepted55["audits"]==prior_batch_ci02["module_audits"][module55] and accepted55["markers"]==prior_batch_ci02["module_markers"][module55]
 assert accepted55["original_Q_count"]==1 and ci02_out["qualified_audits"]==2 and ci02_out["completion_markers"]==1 and ci02_out["original_Q_endpoints"]==1
 assert ci02_out["failed"]==ci02_actual["failed"] and len(ci02_out["failed"])==1
 assert ci02_out["failed"][0]==ci02_ret["failed_module"]==ci02a["failed"]
 assert ci02_out["failed"][0]["module"]==prior_batch_ci02["fresh_modules"][1] and ci02_out["failed"][0]["returncode"]==1
 assert same_pin(ci02_out["failed"][0]["source"],prior_batch_ci02["new_sources"][p["fresh_modules"][0]])
 assert ci02_out["unattempted"]==ci02_actual["unattempted"]==ci02a["unattempted"]==prior_batch_ci02["fresh_modules"][2:]
 assert p["fresh_modules"]==prior_batch_ci02["fresh_modules"][1:] and p["order"]==prior_batch_ci02["order"]
 assert module55 not in p["fresh_modules"] and module55 in p["cached_objects"]
 assert {m:v for m,v in p["cached_objects"].items() if m!=module55}==prior_batch_ci02["cached_objects"]
 assert p["sources"][module55]["kind"]=="checked_fixed16_ci02_dependency"
 assert ci02_ret["container_count"]==ci02_ret["logical_objects"]==ci02_ret["external_fragments"]==1
 assert ci02_ret["object_containers"][0]["audit_passed"] is True and ci02_ret["object_containers"][0]["dependency_rebuild"] is False
 assert same_pin(ci02_ret["object_containers"][0]["source"],accepted55["source"]) and same_pin(ci02_ret["object_containers"][0]["object"],accepted55["object"])
 assert same_pin(ci02_ret["object_containers"][0]["record"]["pin"],ci02a["physical_container"]["pin"])
 assert ci02_ret["reused_objects"]==127 and ci02_ret["reused_physical_containers"]==63
 assert ci02_ret["root_opaque_reads"]==ci02_ret["root_object_decodes"]==ci02_ret["dependency_rebuilds"]==ci02_ret["retries"]==0
 assert ci02_ret["no_original_replay"] is True and ci02_out["original_request_count"]==1 and ci02a["original_consumed_once"] is True
 assert ci02_out["failed_module_accepted"] is False and ci02_out["canonical_acceptance"] is False
 assert ci02_append["status"]=="PASS" and ci02_append["checks_passed"]==34 and ci02_append["checks_failed"]==[]
 assert same_pin(ci02_append["old_selected"],ci02a["selected_before"]) and same_pin(ci02_append["new_selected"],ci02a["selected_after"])
 assert same_pin(ci02_append["old_global"],ci02a["global_before"]) and same_pin(ci02_append["new_global"],ci02a["global_after"])
 assert ci02_append["accepted_module"]==module55 and same_pin(ci02_append["accepted_object"],accepted55["object"])
 assert ci02_cache_after["objects"]==ci02_cache_before["objects"]+[ci02a["accepted_row"]]
 assert ci02_cache_after["packs"]==ci02_cache_before["packs"]+[ci02a["physical_container"]]
 assert ci02_cache_after["selected_object_count"]==128 and ci02_cache_after["pack_count"]==64
 assert ci02_global_after["objects"]==batch_global["objects"]+[ci02a["accepted_row"]] and ci02_global_after["packs"]==batch_global["packs"]+[ci02a["physical_container"]]
 assert ci02_global_after["selected_object_count"]==142 and ci02_global_after["pack_count"]==86
 assert same_pin(ci02a["accepted_row"]["source"],accepted55["source"]) and same_pin(ci02a["accepted_row"]["object"],accepted55["object"])
 assert same_pin(p["controls"]["cache_pack_index.json"],ci02a["selected_after"]) and same_pin(p["global_retained_cache"]["cache_index"],ci02a["global_after"])
 assert p["global_retained_cache"]["objects"]==142 and p["global_retained_cache"]["packs"]==86
 assert len(ci02_docs["workflow_catalog"])==ci02a["workflow_count"]==p["inherited_workflow_count"]==152
 assert same_pin(p["inherited_workflow_catalog"],ci02a["workflow_catalog"])
 assert p["limits"]==prior_batch_ci02["limits"]
 assert p["workflow_limits"]["compiler_step_minutes"]==prior_batch_ci02["workflow_limits"]["compiler_step_minutes"]==335
 assert p["workflow_limits"]["job_minutes"]==prior_batch_ci02["workflow_limits"]["job_minutes"]==355
 stage_raw=(bundle/"history/batch15_ci03/stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["schema"]=="d64b-fixed15-current-runtime-stage-v1" and stage["case_id"]==p["case_id"]
 assert stage["counts"]=={"inventory":143,"cached":128,"physical_packs":64,"primary_packs":54,"selected":139,"selected_checked":124,"required_primary":50,"required_physical":60,"fresh":15,"audits":30,"markers":15,"original_Q":15}==p["batch_counts"]
 assert stage["accepted_phase55"]==ci02a and same_pin(stage["accepted_cache_index"],ci02a["selected_after"])
 assert same_pin(stage["ci02_selector_trace"],p["batch_ci02_selector_trace"])
 assert stage["fresh_modules"]==p["fresh_modules"] and stage["new_sources"]==p["new_sources"]
 assert stage["audits"]==p["module_audits"] and stage["markers"]==p["module_markers"]
 assert p["audit_count"]==30 and p["completion_marker_count"]==15 and p["original_Q_endpoint_count"]==15
 assert len(p["source_review_contracts"])==15 and [c["module"] for c in p["source_review_contracts"]]==p["fresh_modules"]
 assert stage["source_proof_edits"]==p["runtime_author_source_edits"]==0 and stage["source_review_replays"]==0
 assert stage["reviewed_source_repair_sites"]==p["reviewed_source_repair_sites"]==12
 assert stage["canonical_acceptance"] is False and stage["First228_witness"] is False and stage["global_exclusion"] is False and stage["execution_authorized"] is False
 successors=stage["source_successor_pins"];assert len(successors)==10 and set(successors)==set(stage["source_successors"])
 for m in p["order"]:
  assert p["sources"][m]["imports"]==prior_batch_ci02["sources"][m]["imports"] and p["sources"][m]["relative_path"]==prior_batch_ci02["sources"][m]["relative_path"]
  if m in successors:assert same_pin(p["sources"][m]["pin"],successors[m]) and not same_pin(p["sources"][m]["pin"],prior_batch_ci02["sources"][m]["pin"])
  else:assert same_pin(p["sources"][m]["pin"],prior_batch_ci02["sources"][m]["pin"])
 for c in p["source_review_contracts"]:
  m=c["module"];assert same_pin(c["pin"],stage["source_peers"][m]) and same_pin(c["source_packet"],stage["source_packets"][m])
  assert c["source_review_checks_reused"]==stage["source_checks_reused"][m] and c["source_review_replays"]==0
  assert p["module_audits"][m]==prior_batch_ci02["module_audits"][m] and p["module_markers"][m]==prior_batch_ci02["module_markers"][m]
  assert p["module_original_Q_counts"][m]==prior_batch_ci02["module_original_Q_counts"][m]==len(stage["original_Q"][m])
 assert p["parent_actual_authority"]==ci02a and same_pin(p["prior_runtime_review"],ci02a["runtime_peer"])
 # Restore only the current fixed14 input after all preserved historical guards.
 p=current_batch14_p
 ci03a=p["batch_ci03_authority"];ci03_docs={}
 for filename,key in (("runtime_packet","runtime_packet"),("input","input"),("tree_index","tree_index"),("owner_review","owner_review"),("runtime_peer","runtime_peer"),("root_release","root_release"),("actual_binding","actual"),("actual_outcome","outcome"),("actual_retention","retention"),("cache_append","append"),("selected_cache_before","selected_before"),("selected_cache_after","selected_after"),("global_snapshot_after","global_after"),("workflow_catalog","workflow_catalog"),("stage","prior_stage")):
  b=(bundle/("history/batch15_ci03/"+filename+".json")).read_bytes();exact(b,ci03a[key]);ci03_docs[filename]=json.loads(b)
 trace_raw=(bundle/"source_packets/batch_ci03_selector_trace.json").read_bytes();exact(trace_raw,p["batch_ci03_selector_trace"]);trace=json.loads(trace_raw)
 assert trace["case_id"]==CASE and trace["guard_count"]==len(trace["guards"])==78
 for guard in trace["guards"]:
  filename=guard["file"];assert filename.startswith("history/batch15_ci03/") and filename.endswith(".json")
  label=filename[len("history/batch15_ci03/"):-5]
  assert resolve(ci03_docs[label],guard["selector"])==guard["expected"],("CI03 partial-success selector",label,guard["selector"])
 ci03_actual=ci03_docs["actual_binding"];ci03_out=ci03_docs["actual_outcome"];ci03_ret=ci03_docs["actual_retention"]
 ci03_append=ci03_docs["cache_append"];ci03_peer=ci03_docs["runtime_peer"]
 ci03_cache_before=ci03_docs["selected_cache_before"];ci03_cache_after=ci03_docs["selected_cache_after"];ci03_global_after=ci03_docs["global_snapshot_after"]
 assert ci03_actual["status"]=="PASS" and ci03_actual["checks_passed"]==710 and ci03_actual["checks_failed"]==[]
 assert ci03_out["actual_checks"]==710 and same_pin(ci03_out["actual_comparison"],ci03a["actual"])
 assert ci03_out["candidate"]==ci03_actual["candidate"]==ci03a["candidate"]==p["proposed_base"]["commit"]
 assert ci03a["tree"]==p["proposed_base"]["tree"]
 assert ci03_out["run_id"]==ci03_actual["run_id"]==ci03a["run_id"]==52283157702
 assert ci03_out["job_id"]==ci03_actual["job_id"]==ci03a["job_id"]==161688113627
 assert ci03_peer["independent_runtime_review_passed"] is True and ci03_peer["checks_passed"]==3328 and ci03_peer["checks_failed"]==[]
 assert same_pin(ci03_peer["input"],identity(prior_batch_ci03_raw)) and same_pin(ci03_peer["tree_index"],ci03a["tree_index"])
 assert same_pin(ci03_ret["outcome"],ci03a["outcome"]) and same_pin(ci03_ret["actual"],ci03a["actual"])
 assert ci03_out["accepted"]==ci03_actual["accepted"] and len(ci03_out["accepted"])==1
 acceptedNoFour=ci03_out["accepted"][0];moduleNoFour="P196.N228ClosingPrefix85.Phase55NoFourHead"
 moduleTwo="P196.N228ClosingPrefix85.Phase55TwoCoefficientBoundary"
 assert acceptedNoFour["module"]==moduleNoFour and acceptedNoFour==ci03a["accepted"]
 assert same_pin(acceptedNoFour["source"],prior_batch_ci03["new_sources"][moduleNoFour])
 assert same_pin(acceptedNoFour["source"],p["sources"][moduleNoFour]["pin"]) and same_pin(acceptedNoFour["object"],p["cached_objects"][moduleNoFour])
 assert acceptedNoFour["audits"]==prior_batch_ci03["module_audits"][moduleNoFour] and acceptedNoFour["markers"]==prior_batch_ci03["module_markers"][moduleNoFour]
 assert acceptedNoFour["original_Q_count"]==1 and ci03_out["qualified_audits"]==2 and ci03_out["completion_markers"]==1 and ci03_out["original_Q_endpoints"]==1
 assert ci03_out["failed"]==ci03_actual["failed"] and len(ci03_out["failed"])==1
 assert ci03_out["failed"][0]==ci03a["failed"] and ci03_out["failed"][0]["module"]==moduleTwo and ci03_out["failed"][0]["returncode"]==1
 assert same_pin(ci03_out["failed"][0]["source"],prior_batch_ci03["new_sources"][moduleTwo])
 failed_log=(bundle/"history/batch15_ci03/failed_compiler_log.txt").read_bytes();exact(failed_log,ci03a["failed_log"])
 assert failed_log==b"INTERNAL PANIC: out of memory\n" and ci03_out["failed_log_exact"]==failed_log.decode() and ci03_out["failure_location_not_reported"] is True
 assert ci03_out["unattempted"]==ci03_actual["unattempted"]==ci03a["unattempted"]==prior_batch_ci03["fresh_modules"][2:]
 assert ci03_out["actual_compiler_invocations"]==ci03_actual["actual_compiler_invocations"]==2
 assert ci03_out["cached_objects_reused"]==ci03_actual["cached_dependencies"]==128 and ci03_out["opaque_packs_reused"]==64
 assert p["fresh_modules"]==prior_batch_ci03["fresh_modules"][1:] and p["order"]==prior_batch_ci03["order"]
 assert p["fresh_modules"][0]==moduleTwo and moduleNoFour not in p["fresh_modules"] and moduleNoFour in p["cached_objects"]
 assert {m:v for m,v in p["cached_objects"].items() if m!=moduleNoFour}==prior_batch_ci03["cached_objects"]
 assert p["sources"][moduleNoFour]["kind"]=="checked_fixed15_ci03_dependency"
 retainedNoFour=ci03_ret["accepted_object_metadata"]
 assert retainedNoFour["module"]==moduleNoFour and retainedNoFour["audit_passed"] is True and retainedNoFour["dependency_rebuild"] is False
 assert same_pin(retainedNoFour["source"],acceptedNoFour["source"]) and same_pin(retainedNoFour["object"],acceptedNoFour["object"])
 assert retainedNoFour["part"]==retainedNoFour["parts"]==1 and same_pin(retainedNoFour["record"]["pin"],ci03a["physical_container"]["pin"])
 assert ci03_ret["opaque_object_read"] is False and ci03_ret["object_decompression"] is False and ci03_ret["failed_or_unattempted_objects_added"] is False
 assert ci03_ret["all_prior_failed_and_unknown_results_retained"] is True
 assert ci03_ret["original_consumed"] is True and ci03_out["original_consumed"] is True and ci03a["original_consumed_once"] is True
 assert ci03_ret["original_requests"]==ci03_out["original_endpoint_requests"]==1 and same_pin(ci03_ret["original"],ci03a["original"])
 assert ci03_append["status"]=="PASS" and ci03_append["checks_passed"]==231 and ci03_append["checks_failed"]==[]
 assert same_pin(ci03_append["selected"],ci03a["selected_after"]) and same_pin(ci03_append["main"],ci03a["global_after"]) and same_pin(ci03_append["actual"],ci03a["actual"])
 assert ci03_append["accepted_object"]==ci03a["accepted_row"] and ci03_append["opaque_container"]==ci03a["physical_container"]
 assert ci03_append["comparison_invocations"]==1 and ci03_append["compiler_invocations"]==ci03_append["original_requests"]==ci03_append["opaque_reads"]==0
 assert ci03_cache_after["objects"]==ci03_cache_before["objects"]+[ci03a["accepted_row"]]
 assert ci03_cache_after["packs"]==ci03_cache_before["packs"]+[ci03a["physical_container"]]
 assert ci03_cache_after["selected_object_count"]==129 and ci03_cache_after["pack_count"]==65
 assert ci03_global_after["objects"]==ci02_global_after["objects"]+[ci03a["accepted_row"]] and ci03_global_after["packs"]==ci02_global_after["packs"]+[ci03a["physical_container"]]
 assert ci03_global_after["selected_object_count"]==143 and ci03_global_after["pack_count"]==87
 assert same_pin(ci03a["accepted_row"]["source"],acceptedNoFour["source"]) and same_pin(ci03a["accepted_row"]["object"],acceptedNoFour["object"])
 assert same_pin(p["controls"]["cache_pack_index.json"],ci03a["selected_after"]) and same_pin(p["global_retained_cache"]["cache_index"],ci03a["global_after"])
 assert p["global_retained_cache"]["objects"]==143 and p["global_retained_cache"]["packs"]==87
 assert len(ci03_docs["workflow_catalog"])==ci03a["workflow_count"]==p["inherited_workflow_count"]==153
 assert same_pin(p["inherited_workflow_catalog"],ci03a["workflow_catalog"])
 assert p["limits"]==prior_batch_ci03["limits"]
 assert p["workflow_limits"]["compiler_step_minutes"]==prior_batch_ci03["workflow_limits"]["compiler_step_minutes"]==335
 assert p["workflow_limits"]["job_minutes"]==prior_batch_ci03["workflow_limits"]["job_minutes"]==355
 stage_raw=(bundle/"source_packets/batch_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["schema"]=="d64b-fixed14-current-runtime-stage-v1" and stage["case_id"]==CASE
 assert stage["counts"]=={"inventory":143,"cached":129,"physical_packs":65,"primary_packs":55,"selected":139,"selected_checked":125,"required_primary":51,"required_physical":61,"fresh":14,"audits":28,"markers":14,"original_Q":14}==p["batch_counts"]
 assert stage["accepted_NoFour"]==ci03a and same_pin(stage["accepted_cache_index"],ci03a["selected_after"])
 assert same_pin(stage["ci03_selector_trace"],p["batch_ci03_selector_trace"])
 assert stage["fresh_modules"]==p["fresh_modules"] and stage["new_sources"]==p["new_sources"]
 assert stage["audits"]==p["module_audits"] and stage["markers"]==p["module_markers"]
 assert p["audit_count"]==28 and p["completion_marker_count"]==14 and p["original_Q_endpoint_count"]==14
 assert len(p["source_review_contracts"])==14 and [c["module"] for c in p["source_review_contracts"]]==p["fresh_modules"]
 assert stage["source_proof_edits"]==p["runtime_author_source_edits"]==0 and stage["source_review_replays"]==0
 assert stage["reviewed_source_repair_sites"]==p["reviewed_source_repair_sites"]==4
 assert stage["canonical_acceptance"] is False and stage["First228_witness"] is False and stage["global_exclusion"] is False and stage["execution_authorized"] is False
 assert stage["source_successors"]==[moduleTwo] and set(stage["source_successor_pins"])=={moduleTwo}
 for m in p["order"]:
  assert p["sources"][m]["imports"]==prior_batch_ci03["sources"][m]["imports"] and p["sources"][m]["relative_path"]==prior_batch_ci03["sources"][m]["relative_path"]
  if m==moduleTwo:assert same_pin(p["sources"][m]["pin"],stage["source_successor_pins"][m]) and not same_pin(p["sources"][m]["pin"],prior_batch_ci03["sources"][m]["pin"])
  else:assert same_pin(p["sources"][m]["pin"],prior_batch_ci03["sources"][m]["pin"])
 for c in p["source_review_contracts"]:
  m=c["module"];assert same_pin(c["pin"],stage["source_peers"][m]) and same_pin(c["source_packet"],stage["source_packets"][m])
  assert c["source_review_checks_reused"]==stage["source_checks_reused"][m] and c["source_review_replays"]==0
  assert p["module_audits"][m]==prior_batch_ci03["module_audits"][m] and p["module_markers"][m]==prior_batch_ci03["module_markers"][m]
  assert p["module_original_Q_counts"][m]==prior_batch_ci03["module_original_Q_counts"][m]==len(stage["original_Q"][m])
 tc_contract=p["source_review_contracts"][0]
 tc_peer_raw=safe(bundle,tc_contract["file"]).read_bytes();exact(tc_peer_raw,tc_contract["pin"]);tc_peer=json.loads(tc_peer_raw)
 tc_packet_raw=safe(bundle,tc_contract["source_packet_file"]).read_bytes();exact(tc_packet_raw,tc_contract["source_packet"]);tc_packet=json.loads(tc_packet_raw)
 assert tc_peer["independent_source_review_passed"] is True and tc_peer["checks_passed"]==1060 and tc_peer["checks_failed"]==[]
 assert same_pin(tc_peer["source"],p["new_sources"][moduleTwo]) and same_pin(tc_peer["source_packet"],tc_contract["source_packet"]) and same_pin(tc_packet["source"]["pin"],p["new_sources"][moduleTwo])
 assert tc_peer["source_compiled"] is False and tc_peer["kernel_accepted"] is False and tc_peer["accepted_NoFour_recompilation"] is False
 assert p["parent_actual_authority"]==ci03a and same_pin(p["prior_runtime_review"],ci03a["runtime_peer"])
 evidence=p["evidence_limits"]
 control_count=len(set(p["controls"])|{"ci_input.json","root_ci_release.json","migration_delta.json","README.md"})
 assert evidence["control_files"]==control_count and evidence["cached_reuse_records"]==129
 assert evidence["fresh_records_per_module"]==4 and evidence["fresh_modules"]==14 and evidence["run_fixed_records"]==2
 assert evidence["ordinary_outer_records"]==3 and evidence["outer_fixed_records"]==4 and evidence["ordinary_evidence_records"]==2 and evidence["evidence_fixed_records"]==3
 assert evidence["min_object_parts"]==14 and evidence["min_total_files"]==control_count+206
 assert evidence["max_object_parts_when_completed"]==67108864//2000000+14==47
 assert evidence["max_completed_before_publisher"]==control_count+241 and evidence["max_completed_after_publisher"]==control_count+243
 assert evidence["max_completed_after_publisher"]<=evidence["new_file_limit"]==600
 assert evidence["total_byte_cap"]==536870912 and evidence["individual_byte_cap"]==134217728 and evidence["blob_create_cap"]==160 and evidence["inline_envelope_byte_cap"]==67108864
 header=subprocess.run(["git","cat-file","-p","HEAD"],cwd=repo,env={"PATH":"/usr/bin:/bin"},stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout.decode().split("\n\n",1)[0]
 assert [line[7:] for line in header.splitlines() if line.startswith("parent ")]==[p["proposed_base"]["commit"]]
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==129 and expected["cache_packs"]==65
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
 assert p["selected_source_count"]==139 and p["selected_checked_parents"]==125
 assert selected["order"]==p["selected_modules"]==[m for m in p["order"] if m not in p["cache_only_modules"]]
 assert len(selected["sources"])==139 and set(selected["sources"])==set(selected["order"])
 assert selected["counts"]=={"sources":139,"accepted_dependencies":73,"locally_checked_dependencies":52,"new_uncompiled":14}
 assert len(p["cache_only_modules"])==4
 assert set(p["cache_only_modules"])==set(p["cached_objects"])-set(stage["required_parent_modules"]) and p["cache_only_modules"]==stage["cache_only_modules"]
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
 assert index["schema"]=="d64b-batch15-exact-checked-cache-union-v1"
 assert index["pack_count"]==65 and index["selected_object_count"]==129
 assert len(index["packs"])==65 and len(index["objects"])==129
 assert [r["module"] for r in index["objects"]]==p["order"][:129]
 assert len({r["module"] for r in index["objects"]})==129 and len({r["id"] for r in index["packs"]})==65
 assert same_pin(index["prior_phase57_selected"],batch_authority["selected_after"])
 assert same_pin(index["prior_phase57_baseline"],batch_authority["selected_before"])
 assert same_pin(index["current_global"],ci03a["global_after"])
 assert index["phase57_actual"]==batch_append["authority"]
 phase6_cache_raw=(bundle/"history/batch_inputs/phase6_cache.json").read_bytes();exact(phase6_cache_raw,index["additional_checked_selection"]);phase6_cache=json.loads(phase6_cache_raw)
 base_modules={r["module"] for r in batch_selected["objects"]}
 extra_rows=[r for r in phase6_cache["objects"] if r["module"] not in base_modules]
 base_pack_ids={r["id"] for r in batch_selected["packs"]}
 extra_packs=[r for r in phase6_cache["packs"] if r["id"] not in base_pack_ids]
 assert len(extra_rows)==20 and len(extra_packs)==26
 assert index["objects"]==batch_selected["objects"]+extra_rows+[ci02a["accepted_row"],ci03a["accepted_row"]]
 assert index["packs"]==batch_selected["packs"]+extra_packs+[ci02a["physical_container"],ci03a["physical_container"]]
 global_rows={r["module"]:r for r in ci03_global_after["objects"]};global_packs={r["id"]:r for r in ci03_global_after["packs"]}
 assert all(r==global_rows[r["module"]] for r in index["objects"])
 assert all(r==global_packs[r["id"]] for r in index["packs"])
 used_primary={r["pack_id"] for r in index["objects"]}
 used_pack_ids=used_primary|{part["pack_id"] for row in index["objects"] for part in row.get("data_parts",[])}
 assert len(used_primary)==55 and len(used_pack_ids)==65 and {r["id"] for r in index["packs"]}==used_pack_ids
 assert sorted(used_primary)==index["all_primary_pack_ids"] and sorted(used_pack_ids)==index["all_physical_pack_ids"]
 required_rows=[r for r in index["objects"] if r["module"] in stage["required_parent_modules"]]
 assert len(required_rows)==125 and {r["module"] for r in required_rows}==set(stage["required_parent_modules"])
 required_primary={r["pack_id"] for r in required_rows}
 required_physical=required_primary|{part["pack_id"] for r in required_rows for part in r.get("data_parts",[])}
 assert sorted(required_primary)==stage["required_primary_pack_ids"] and len(required_primary)==51
 assert sorted(required_physical)==stage["required_physical_pack_ids"] and len(required_physical)==61
 assert required_primary<=required_physical<=used_pack_ids and {85,86,87}<=required_primary
 assert p["required_parent_pack_layout"]["primary_ids"]==stage["required_primary_pack_ids"] and p["required_parent_pack_layout"]["physical_ids"]==stage["required_physical_pack_ids"]
 assert p["required_parent_pack_layout"]["all_retained_pack_ids"]==[r["id"] for r in index["packs"]]
 assert index["cache_only_modules"]==stage["cache_only_modules"]==p["cache_only_modules"]
 assert all(p["sources"][r["module"]]["kind"]==(batch_ci04_input["sources"][r["module"]]["kind"] if r["module"] in batch_ci04_input["cached_objects"] else r["source_kind"]) for r in index["objects"])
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":p["cache_count"],"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
