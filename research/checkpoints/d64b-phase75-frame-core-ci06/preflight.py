#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-phase75-frame-core-ci06"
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
def validate_prior_pair02(bundle,p):
 # This independent pair selects70 accepted objects from the unchanged global122/64 cache.
 prior_raw=(bundle/"history/ci03/ci_input.json").read_bytes();prior_input=json.loads(prior_raw)
 prior_index_raw=(bundle/"history/ci03/cache_pack_index.json").read_bytes();prior_index=json.loads(prior_index_raw)
 prior_out_raw=(bundle/"history/ci03/actual_outcome.json").read_bytes();prior_out=json.loads(prior_out_raw)
 prior_ret_raw=(bundle/"history/ci03/actual_retention.json").read_bytes();prior_ret=json.loads(prior_ret_raw)
 prior_actual_raw=(bundle/"history/ci03/actual_binding.json").read_bytes();prior_actual=json.loads(prior_actual_raw)
 prior_peer_raw=(bundle/"history/ci03/runtime_peer.json").read_bytes();prior_peer=json.loads(prior_peer_raw)
 authority=p["parent_actual_authority"]
 for label,data in (("input",prior_raw),("cache_index",prior_index_raw),("outcome",prior_out_raw),("retention",prior_ret_raw),("actual_binding",prior_actual_raw),("runtime_peer",prior_peer_raw)):
  exact(data,authority[label])
 assert prior_out["status"]=="REJECTED_PAIRED_SEAM_NO_NEW_OBJECTS"
 assert prior_ret["status"]=="RETAIN_122_OBJECTS_64_PACKS_NO_REPLAY"
 assert prior_actual["status"]=="PASS_EXACT_FAILED_ACTUAL_RUN" and prior_actual["checks_passed"]==279 and prior_actual["checks_failed"]==[]
 assert prior_peer["status"].startswith("PASS") and prior_peer["checks_passed"]==3337 and prior_peer["checks_failed"]==[]
 assert prior_out["candidate"]==prior_ret["candidate"]==prior_actual["candidate"]==p["historical_cache_base"]["commit"]
 assert prior_out["tree"]==prior_ret["tree"]==p["historical_cache_base"]["tree"]
 assert prior_out["run_id"]==prior_ret["run_id"]==prior_actual["run_id"]==52173100057
 assert prior_out["job_id"]==prior_ret["job_id"]==prior_actual["job_id"]==161332601383
 assert same_pin(prior_out["input"],identity(prior_raw)) and same_pin(prior_ret["input"],identity(prior_raw))
 assert same_pin(prior_peer["input"],identity(prior_raw)) and same_pin(prior_out["runtime_peer"],identity(prior_peer_raw))
 assert same_pin(prior_ret["outcome"],identity(prior_out_raw)) and same_pin(prior_out["actual_binding"],identity(prior_actual_raw))
 assert same_pin(prior_ret["actual_binding"],identity(prior_actual_raw))
 assert same_pin(prior_ret["prior_cache_index"],identity(prior_index_raw))
 assert same_pin(prior_input["controls"]["cache_pack_index.json"],identity(prior_index_raw))
 assert prior_out["compiler_invocations"]==prior_ret["compiler_invocations"]==1
 assert prior_out["dependency_rebuilds"]==prior_out["known_success_reconstructions"]==prior_out["retries"]==0
 assert prior_out["successful_sources"]==prior_out["successful_results"]==prior_out["successful_audits"]==prior_out["new_objects"]==[]
 assert prior_ret["new_objects"]==prior_ret["new_object_containers"]==[] and prior_ret["failed_object"] is None
 assert prior_ret["all_prior_objects_preserved_without_rebuild"] is True
 assert prior_out["cache_objects_before"]==prior_out["cache_objects_after"]==prior_ret["new_cache_objects"]==prior_actual["total_checked_objects"]==122
 assert prior_out["cache_packs_before"]==prior_out["cache_packs_after"]==prior_ret["new_cache_packs"]==prior_actual["total_packs"]==64
 failed=prior_out["failed_result"]
 assert failed==prior_ret["failed_result"]==prior_actual["failed"] and failed["returncode"]==1 and failed["output"] is None
 assert prior_out["failed_source_accepted"] is False and prior_ret["failed_source_accepted"] is False
 assert prior_out["unattempted_sources"]==prior_ret["unattempted_sources"] and len(prior_out["unattempted_sources"])==3
 assert all(x["module"] not in p["sources"] for x in [failed]+prior_out["unattempted_sources"])
 assert prior_input["cache_count"]==len(prior_input["cached_objects"])==122
 assert prior_index["selected_object_count"]==len(prior_index["objects"])==122 and prior_index["pack_count"]==len(prior_index["packs"])==64
 assert p["order"][:70]==[m for m in prior_input["order"] if m in p["cached_objects"]]
 assert set(p["cached_objects"])==set(p["order"][:70])
 for module in p["order"][:70]:
  assert p["sources"][module]==prior_input["sources"][module] and p["sources"][module]["kind"]=="accepted_dependency"
  assert same_pin(p["cached_objects"][module],prior_input["cached_objects"][module])
 assert all(m not in prior_input["sources"] for m in p["fresh_modules"])
 assert p["fresh_modules"]==["P196.N228ClosingPrefix85.Phase75TailResidualColumns","P196.N228ClosingPrefix85.Phase75ResidualFramePeeling"]
 assert p["sources"][p["fresh_modules"][0]]["imports"]==["P196.N76LiteralBridge.Adapter"]
 assert p["sources"][p["fresh_modules"][1]]["imports"]==[p["fresh_modules"][0]]
 assert p["module_original_Q_counts"]=={m:0 for m in p["fresh_modules"]}
 assert p["audit_count"]==11 and p["completion_marker_count"]==2 and p["original_Q_endpoint_count"]==0
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 # The immediate failed pair is ancestry/history, not a successful object authority.
 pair_raw=(bundle/"history/frame_pair_ci01/ci_input.json").read_bytes();pair_input=json.loads(pair_raw)
 pair_index_raw=(bundle/"history/frame_pair_ci01/cache_pack_index.json").read_bytes()
 pair_out_raw=(bundle/"history/frame_pair_ci01/actual_outcome.json").read_bytes();pair_out=json.loads(pair_out_raw)
 pair_ret_raw=(bundle/"history/frame_pair_ci01/actual_retention.json").read_bytes();pair_ret=json.loads(pair_ret_raw)
 pair_actual_raw=(bundle/"history/frame_pair_ci01/actual_binding.json").read_bytes();pair_actual=json.loads(pair_actual_raw)
 pair_peer_raw=(bundle/"history/frame_pair_ci01/runtime_peer.json").read_bytes();pair_peer=json.loads(pair_peer_raw)
 pair_authority=p["prior_pair_authority"]
 for label,data in (("input",pair_raw),("cache_index",pair_index_raw),("outcome",pair_out_raw),("retention",pair_ret_raw),("actual_binding",pair_actual_raw),("runtime_peer",pair_peer_raw)):
  exact(data,pair_authority[label])
 assert pair_out["status"]=="FIRST_FRESH_SOURCE_REJECTED" and pair_ret["status"]=="RETAIN_GLOBAL_122_64_NO_REPLAY"
 assert pair_actual["status"]=="PASS_EXACT_FAILED_ACTUAL_RUN" and pair_actual["checks_passed"]==175 and pair_actual["checks_failed"]==[]
 assert pair_peer["status"].startswith("PASS") and pair_peer["checks_passed"]==3623 and pair_peer["checks_failed"]==[]
 assert pair_out["candidate"]==pair_ret["candidate"]==p["proposed_base"]["commit"]
 assert pair_out["tree"]==pair_ret["tree"]==p["proposed_base"]["tree"]
 assert pair_out["run_id"]==pair_ret["run_id"]==52177201771 and pair_out["job_id"]==pair_ret["job_id"]==161345952430
 assert same_pin(pair_out["input"],identity(pair_raw)) and same_pin(pair_ret["input"],identity(pair_raw)) and same_pin(pair_peer["input"],identity(pair_raw))
 assert same_pin(pair_ret["outcome"],identity(pair_out_raw)) and same_pin(pair_out["actual_binding"],identity(pair_actual_raw)) and same_pin(pair_ret["actual_binding"],identity(pair_actual_raw))
 assert pair_out["failed"]==pair_ret["failed"]==pair_actual["failed"]
 pair_failed=pair_out["failed"]
 assert pair_failed["module"]==p["fresh_modules"][0] and pair_failed["returncode"]==1 and pair_failed["wall_timeout"] is False and pair_failed["error"] is None and pair_failed["output"] is None
 assert same_pin(pair_failed["source"],pair_input["sources"][p["fresh_modules"][0]]["pin"])
 assert pair_out["unattempted"]==pair_ret["unattempted"] and len(pair_out["unattempted"])==1
 assert pair_out["unattempted"][0]["module"]==p["fresh_modules"][1] and pair_actual["unattempted"]==[p["fresh_modules"][1]]
 assert same_pin(pair_out["unattempted"][0]["source"],pair_input["sources"][p["fresh_modules"][1]]["pin"])
 assert pair_out["compiler_invocations"]==pair_ret["compiler_invocations"]==1 and pair_out["dependency_rebuilds"]==pair_ret["dependency_rebuilds"]==0
 assert pair_out["accepted_fresh"]==pair_ret["accepted_fresh"]==pair_actual["accepted_fresh"]==0
 assert pair_out["new_objects"]==pair_ret["new_objects"]==[] and pair_ret["failed_source_accepted"] is False
 assert pair_out["selected_cache_reused"]==pair_ret["selected_cache_reused"]==70 and pair_out["selected_packs"]==pair_ret["selected_packs"]==4
 assert pair_out["global_cache"]==pair_ret["global_cache"] and pair_out["global_cache"]["objects"]==pair_ret["new_cache_objects"]==pair_actual["global_objects"]==122
 assert pair_out["global_cache"]["packs"]==pair_ret["new_cache_packs"]==pair_actual["global_packs"]==64
 assert same_pin(pair_out["global_cache"]["authority"],identity(prior_ret_raw))
 assert p["global_retained_cache"]["objects"]==122 and p["global_retained_cache"]["packs"]==64 and same_pin(p["global_retained_cache"]["authority"],identity(pair_ret_raw))
 assert pair_input["order"]==p["order"] and pair_input["fresh_modules"]==p["fresh_modules"] and pair_input["cached_objects"]==p["cached_objects"]
 assert same_pin(identity(pair_index_raw),p["controls"]["cache_pack_index.json"]) and same_pin(pair_input["controls"]["cache_pack_index.json"],identity(pair_index_raw))
 assert pair_input["module_audits"]==p["module_audits"] and pair_input["module_markers"]==p["module_markers"] and pair_input["module_original_Q_counts"]==p["module_original_Q_counts"]
 assert pair_input["limits"]==p["limits"] and pair_input["allowed_axioms"]==p["allowed_axioms"]
 assert len(p["reviewed_source_replacements"])==2
 for k,m in enumerate(p["fresh_modules"]):
  change=p["reviewed_source_replacements"][k]
  assert change["module"]==m and same_pin(change["before"],pair_input["sources"][m]["pin"]) and same_pin(change["after"],p["sources"][m]["pin"])
  assert change["before"]["git_blob"]!=change["after"]["git_blob"] and change["prior_kernel_status"]==("FAILED_LEAN1" if k==0 else "UNATTEMPTED")
  assert p["sources"][m]["imports"]==pair_input["sources"][m]["imports"] and p["sources"][m]["relative_path"]==pair_input["sources"][m]["relative_path"]
 for m in p["order"][:70]:assert p["sources"][m]==pair_input["sources"][m]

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
 assert p["cache_count"]==71 and len(p["fresh_modules"])==1
 assert len(p["order"])==71+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 # Bind CoreCI05's precompiler schema failure without treating its source as failed.
 precompiler={}
 for name,file in (("input","ci_input.json"),("runtime_packet","runtime_packet.json"),("runtime_peer","runtime_peer.json"),("root_release","root_release.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("actual_binding","actual_binding.json"),("manifest","actual_manifest.json"),("complete_records","complete_records.json"),("diagnosis","schema_diagnosis.json")):
  data=(bundle/"history/frame_core_ci05"/file).read_bytes();exact(data,p["precompiler_failure_authority"][name]);precompiler[name]=json.loads(data)
 old_preflight=(bundle/"history/frame_core_ci05/preflight.py").read_bytes();exact(old_preflight,p["precompiler_failure_authority"]["preflight"])
 pi,po,pr,pa,pp,px,pm,pc,pd=(precompiler[k] for k in ("input","outcome","retention","actual_binding","runtime_peer","root_release","manifest","complete_records","diagnosis"))
 for rec in pc["records"].values():exact(rec["body"].encode(),rec["pin"])
 pexception=json.loads(pc["records"]["records/runner_exception.json"]["body"])
 pcollection=json.loads(pc["records"]["collection_complete.json"]["body"])
 pstatus=json.loads(pc["records"]["records/runner_status.json"]["body"])
 assert pi["case_id"]==po["case_id"]==pm["case_id"]=="d64b-phase75-frame-core-ci05"
 assert po["candidate"]==pa["candidate"]==p["proposed_base"]["commit"]=="8b2eb2f80ccc8e3dd0bdbfc732917a4e07052bd8"
 assert po["tree"]==p["proposed_base"]["tree"]=="03f556745795bdb2ec1036741d65c86119297655"
 assert po["sole_parent"]==px["sole_parent"]==p["historical_core04_base"]["commit"] and po["parent_tree"]==px["parent_tree"]==p["historical_core04_base"]["tree"]
 assert po["run_id"]==pa["run_id"]==52208182337 and po["job_id"]==pa["job_id"]==161445516605
 assert po["status"]=="PRECOMPILER_ASSERTION_FAILURE_NO_SOURCE_ATTEMPTED" and pr["status"]=="UNCHANGED_71_CHECKED_OBJECTS_AFTER_PREFLIGHT_FAILURE"
 assert pa["status"]=="PASS_PRECOMPILER_FAILURE_BOUND" and pa["checks_passed"]==128 and pa["checks_failed"]==[]
 assert pp["status"].startswith("PASS") and pp["runtime_review_passed"] is True and pp["checks_passed"]==1795 and pp["checks_failed"]==[]
 assert pi["schema"]=="d64b-frame-core-ci05-portable-input-v1" and p["schema"]=="d64b-portable-reviewed-chain-ci-input-v1"
 assert 'assert p["schema"]=="d64b-portable-reviewed-chain-ci-input-v1" and p["case_id"]==CASE' in old_preflight.decode()
 assert po["diagnosis"]==pa["diagnosis"] and po["diagnosis"]["kind"]=="INPUT_SCHEMA_MISMATCH"
 assert po["diagnosis"]["actual"]==pi["schema"] and po["diagnosis"]["required"]==p["schema"]
 assert same_pin(po["diagnosis"]["preflight"],p["precompiler_failure_authority"]["preflight"])
 assert pd["status"]=="CAUSE_IDENTIFIED_INPUT_SCHEMA_MISMATCH" and pd["passed"]==61 and pd["failed"]==0 and pd["failures"]==[]
 assert pd["cause"]["expected_schema"]==p["schema"] and pd["cause"]["observed_schema"]==pi["schema"] and pd["cause"]["source_attempted"] is False
 assert po["compiler_invocations"]==po["fresh_audits"]==po["new_objects"]==0 and po["lean_exit"] is None
 assert po["accepted"]==po["rejected"]==[] and po["unattempted"]==p["fresh_modules"]
 assert pr["source_repair_required"] is False and pr["runtime_repair_required"] is True and pr["appended_objects"]==[] and pr["failed_source_object_retained"] is False
 assert same_pin(po["source"],p["source"]) and same_pin(pr["source_unattempted"],p["source"]) and same_pin(pd["preserve_source"],p["source"])
 assert pi["sources"]==p["sources"] and pi["order"]==p["order"] and pi["fresh_modules"]==p["fresh_modules"]
 assert pi["cached_objects"]==p["cached_objects"] and pi["cache_count"]==p["cache_count"]==pr["selected_objects"]==71 and pr["selected_packs"]==5
 assert same_pin(po["selected_cache"],p["controls"]["cache_pack_index.json"]) and same_pin(pr["selected_cache"],p["controls"]["cache_pack_index.json"])
 assert pi["limits"]==p["limits"]
 assert pi["workflow_limits"]==p["workflow_limits"]
 assert pi["toolchain"]==p["toolchain"]
 assert pi["compiler_executable"]==p["compiler_executable"]
 assert pi["allowed_axioms"]==p["allowed_axioms"]
 assert pi["module_audits"]==p["module_audits"]
 assert pi["module_markers"]==p["module_markers"]
 assert pi["module_original_Q_counts"]==p["module_original_Q_counts"]
 assert pi["dispatch_limits"]==p["dispatch_limits"]
 assert pi["current_pair_authority"]==p["current_pair_authority"]
 assert pi["current_core_authority"]==p["current_core_authority"]
 assert pi["reviewed_source_replacements"]==p["reviewed_source_replacements"]
 assert same_pin(po["input"],p["precompiler_failure_authority"]["input"])
 assert same_pin(po["runtime_packet"],p["precompiler_failure_authority"]["runtime_packet"])
 assert same_pin(po["runtime_peer"],p["precompiler_failure_authority"]["runtime_peer"])
 assert same_pin(po["root_release"],p["precompiler_failure_authority"]["root_release"])
 assert same_pin(po["actual_binding"],p["precompiler_failure_authority"]["actual_binding"])
 assert same_pin(po["manifest"],p["precompiler_failure_authority"]["manifest"])
 assert same_pin(po["complete_records"],p["precompiler_failure_authority"]["complete_records"])
 assert same_pin(pr["outcome"],p["precompiler_failure_authority"]["outcome"]) and same_pin(pr["actual_binding"],p["precompiler_failure_authority"]["actual_binding"])
 assert same_pin(po["previous_actual"],p["current_core_authority"]["actual_binding"]) and same_pin(pr["prior_retention"],p["current_core_authority"]["retention"])
 assert pa["compiler_invocations_reached"]==pa["new_objects"]==0 and pa["accepted_new_sources"]==[] and pa["unattempted_sources"]==p["fresh_modules"]
 assert pm["result"]=={"status":"NO_FINAL_DRIVER_RESULT"} and pm["object_files"]==[] and pm["full_compiler_logs"]=={}
 assert same_pin(pm["input"],p["precompiler_failure_authority"]["input"])
 assert set(pc["records"])=={"collection_complete.json","records/runner_exception.json","records/runner_status.json"}
 assert pexception=={"status":"RUNNER_EXCEPTION","error_type":"AssertionError","error":"","retries":0,"unchanged_replay":False}
 assert pcollection["compiler_invocations"]==pcollection["new_objects"]==pcollection["quarantined_objects"]==0 and pcollection["inline_payload_emitted"] is False
 assert pstatus["wrapper_returncode"]==1 and pstatus["canonical_acceptance"] is False
 assert po["original_consumed"] is True and pr["original_refetch_authorized"] is False and same_pin(po["original"],pr["original_consumed"]) and same_pin(po["original"],pa["original"])
 assert px["status"].startswith("PASS") and px["execution_authorized"] is True and same_pin(px["input"],p["precompiler_failure_authority"]["input"])
 assert all(c["prior_kernel_status"]=="UNATTEMPTED_IN_CORE05_PRECOMPILER_FAILURE" and same_pin(c["current_source_unattempted_in"],p["precompiler_failure_authority"]["outcome"]) for c in p["source_review_contracts"])
 # Bind the distinct CoreCI03 failure; accepted cache authority remains PairCI02.
 core_input_raw=(bundle/"history/frame_core_ci03/ci_input.json").read_bytes();core_input=json.loads(core_input_raw)
 core_out_raw=(bundle/"history/frame_core_ci03/actual_outcome.json").read_bytes();core_out=json.loads(core_out_raw)
 core_ret_raw=(bundle/"history/frame_core_ci03/actual_retention.json").read_bytes();core_ret=json.loads(core_ret_raw)
 core_act_raw=(bundle/"history/frame_core_ci03/actual_binding.json").read_bytes();core_act=json.loads(core_act_raw)
 core_peer_raw=(bundle/"history/frame_core_ci03/runtime_peer.json").read_bytes();core_peer=json.loads(core_peer_raw)
 core_log=(bundle/"history/frame_core_ci03/core_complete.log").read_bytes()
 core_auth=p["prior_core_authority"]
 for label,data in (("input",core_input_raw),("outcome",core_out_raw),("retention",core_ret_raw),("actual_binding",core_act_raw),("runtime_peer",core_peer_raw),("log",core_log)):
  exact(data,core_auth[label])
 assert core_out["status"]=="COMPILER_FAILURE_RETAINED_REPAIR_REQUIRED" and core_ret["status"]=="COMPLETE_FAILURE_RETAINED"
 assert core_out["case_id"]==core_input["case_id"]=="d64b-phase75-frame-core-ci03"
 assert core_out["candidate"]==p["historical_core03_base"]["commit"]=="e6d296cd970c1acd6acb5d369afda5cf7bf35c03"
 assert core_out["tree"]==p["historical_core03_base"]["tree"]=="31ec611f50e80e9ff0cab258ad799093cf0c4525"
 assert core_out["run_id"]==52188567062 and core_out["job_id"]==161382622650
 assert same_pin(core_out["input"],identity(core_input_raw)) and same_pin(core_ret["outcome"],identity(core_out_raw))
 assert same_pin(core_out["actual_binding"],identity(core_act_raw)) and same_pin(core_ret["actual_binding"],identity(core_act_raw))
 assert core_act["status"]=="PASS_EXACT_RETAINED_COMPILER_FAILURE" and core_act["known_checks_passed"]==330 and core_act["checks_failed"]==[]
 assert core_peer["status"].startswith("PASS") and core_peer["effective_checks"]==2708
 assert same_pin(core_out["runtime_peer"],identity(core_peer_raw))
 assert core_input["order"]==p["order"] and core_input["fresh_modules"]==p["fresh_modules"]
 assert core_input["cached_objects"]==p["cached_objects"] and core_input["current_pair_authority"]==p["current_pair_authority"]
 assert core_input["cache_count"]==p["cache_count"]==71
 assert core_input["limits"]==p["limits"] and core_input["compiler_executable"]==p["compiler_executable"] and core_input["allowed_axioms"]==p["allowed_axioms"]
 assert core_input["module_audits"]==p["module_audits"] and core_input["module_markers"]==p["module_markers"]
 core_failed=core_out["result"]
 assert core_failed==core_act["result"] and core_failed["module"]==p["fresh_modules"][0]
 assert core_failed["returncode"]==1 and core_failed["wall_timeout"] is False and core_failed["error"] is None and core_failed["output"] is None
 assert same_pin(core_failed["source"],core_input["sources"][core_failed["module"]]["pin"]) and same_pin(core_out["source"],core_failed["source"])
 assert same_pin(core_failed["log"],identity(core_log)) and same_pin(core_ret["complete_log"],identity(core_log))
 assert core_out["cached_objects_reused"]==71 and core_out["dependency_compiler_invocations"]==0 and core_out["fresh_compiler_invocations"]==1
 assert core_out["fresh_accepted_objects"]==core_ret["accepted_new_objects"]==core_act["accepted_new_objects"]==0
 assert core_ret["original_requests"]==1 and core_ret["original_replays_forbidden"] is True and core_ret["original_replay"] is False
 assert same_pin(core_out["original"],core_ret["original"]) and same_pin(core_out["original"],core_act["original"])
 assert p["prior_failed_source_replay_authorized"] is False
 # Bind the exact CoreCI04 failure; its rejected leaf supplies no object.
 latest={}
 for name,file in (("input","ci_input.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("actual_binding","actual_binding.json"),("runtime_peer","runtime_peer.json"),("runtime_packet","runtime_packet.json"),("manifest","actual_manifest.json")):
  data=(bundle/"history/frame_core_ci04"/file).read_bytes();exact(data,p["current_core_authority"][name]);latest[name]=json.loads(data)
 latest_log=(bundle/"history/frame_core_ci04/core_complete.log").read_bytes();exact(latest_log,p["current_core_authority"]["log"])
 li,lo,lr,la,lp,lm=(latest[k] for k in ("input","outcome","retention","actual_binding","runtime_peer","manifest"))
 assert li["case_id"]=="d64b-phase75-frame-core-ci04"
 assert lo["status"]=="FAILED_CORE04_RETAIN_71_CHECKED_PARENTS" and lr["status"]=="RETAIN_UNCHANGED_71_OBJECTS_5_PACKS_REJECT_FAILED_CORE"
 assert lo["candidate"]==lr["candidate"]==p["historical_core04_base"]["commit"]=="22cfd5c9133110603a50b5f5ce045e48f74d8cac"
 assert lo["tree"]==lr["tree"]==p["historical_core04_base"]["tree"]=="2f3f0b3bafda8e137a876f195d7207b5d54c4110"
 assert lo["run_id"]==lr["run_id"]==52202890813 and lo["job_id"]==lr["job_id"]==161428564625
 for key in ("input","runtime_peer","runtime_packet","manifest","actual_binding"):
  assert same_pin(lo[key],p["current_core_authority"][key]) and same_pin(lr[key],p["current_core_authority"][key])
 assert same_pin(lr["outcome"],p["current_core_authority"]["outcome"])
 assert la["status"]=="PASS_RETAIN_71_REJECT_CORE04" and la["checks_passed"]==280 and la["checks_failed"]==[]
 assert lp["status"].startswith("PASS") and lp["runtime_review_passed"] is True and lp["checks_passed"]==5052 and lp["checks_failed"]==[]
 assert same_pin(lp["input"],p["current_core_authority"]["input"])
 assert li["order"]==p["order"] and li["fresh_modules"]==p["fresh_modules"]
 assert li["cached_objects"]==p["cached_objects"]==lr["cache_objects"]
 assert li["cache_count"]==lr["selected_object_count"]==la["retained_cache_objects"]==71
 assert lr["selected_pack_count"]==la["retained_cache_packs"]==5 and same_pin(lr["cache_index"],p["controls"]["cache_pack_index.json"])
 for key in ("limits","workflow_limits","toolchain","compiler_executable","allowed_axioms","module_audits","module_markers","module_original_Q_counts"):
  assert li[key]==p[key]
 latest_module=p["fresh_modules"][0]
 assert lo["failed_module"]==latest_module and lo["returncode"]==1 and lo["wall_timeout"] is False
 assert lo["module_accepted"] is False and lo["new_objects"]==[] and lr["failed_core_object"] is None
 assert lo["compiler_invocations"]==1 and lo["queries"]==lo["retries"]==0
 assert lo["original_requests"]==lr["original_requests"]==1 and lo["original_consumed"] is True and lr["original_consumed"] is True
 assert lo["original_replay_authorized"] is False and lr["original_replay_authorized"] is False
 assert same_pin(lo["source"],li["sources"][latest_module]["pin"]) and not same_pin(lo["source"],p["sources"][latest_module]["pin"])
 assert same_pin(lo["log"],identity(latest_log)) and same_pin(lo["original"],lr["original"])
 latest_failed=lm["result"]["results"][-1]
 assert latest_failed["module"]==latest_module and latest_failed["returncode"]==1 and latest_failed["output"] is None and latest_failed["error"] is None
 assert same_pin(latest_failed["source"],lo["source"]) and same_pin(latest_failed["log"],identity(latest_log))
 for m in p["order"][:-1]:
  assert li["sources"][m]==p["sources"][m] and same_pin(lr["cache_source_pins"][m],p["sources"][m]["pin"])
 # Reuse the exact reviewed PairCI02 historical validator on its immutable input.
 old_raw=(bundle/"history/frame_pair_ci02/ci_input.json").read_bytes();old=json.loads(old_raw)
 old_index_raw=(bundle/"history/frame_pair_ci02/cache_pack_index.json").read_bytes();old_index=json.loads(old_index_raw)
 out_raw=(bundle/"history/frame_pair_ci02/actual_outcome.json").read_bytes();out=json.loads(out_raw)
 ret_raw=(bundle/"history/frame_pair_ci02/actual_retention.json").read_bytes();ret=json.loads(ret_raw)
 act_raw=(bundle/"history/frame_pair_ci02/actual_binding.json").read_bytes();act=json.loads(act_raw)
 peer_raw=(bundle/"history/frame_pair_ci02/runtime_peer.json").read_bytes();peer=json.loads(peer_raw)
 global_raw=(bundle/"history/frame_pair_ci02/global_cache127.json").read_bytes();global_index=json.loads(global_raw)
 auth=p["current_pair_authority"]
 for label,data in (("input",old_raw),("cache_index",old_index_raw),("outcome",out_raw),("retention",ret_raw),("actual_binding",act_raw),("runtime_peer",peer_raw),("global_cache",global_raw)):
  exact(data,auth[label])
 validate_prior_pair02(bundle,old)
 assert out["status"]=="COLUMNS_ACCEPTED_CORE_REJECTED" and ret["status"]=="RETAIN_MAIN127_OBJECTS70_PACKS"
 assert act["status"]=="PASS_EXACT_PARTIAL_ACTUAL_RUN" and act["checks_passed"]==188 and act["checks_failed"]==[]
 assert peer["status"].startswith("PASS") and peer["checks_passed"]==2052 and peer["checks_failed"]==[]
 assert out["candidate"]==ret["candidate"]==p["historical_pair_base"]["commit"]=="ffb5336ebab12b185cdca90c48185728e2e65976"
 assert out["tree"]==ret["tree"]==p["historical_pair_base"]["tree"]=="da5046b473208f75b746eeace6cccc1bae0f98d1"
 assert out["run_id"]==ret["run_id"]==52181260927 and out["job_id"]==ret["job_id"]==161359056173
 assert same_pin(out["actual"],identity(act_raw)) and same_pin(ret["actual"],identity(act_raw))
 assert same_pin(ret["outcome"],identity(out_raw)) and same_pin(ret["cache_index"],identity(global_raw))
 assert same_pin(peer["input"],identity(old_raw)) and same_pin(out["independent_runtime_peer"],identity(peer_raw))
 assert out["compiler_invocations"]==2 and out["accepted_recompiles"]==out["retries"]==0
 assert out["original_consumed"] is True and ret["original_consumed_once"] is True
 assert p["order"]==old["order"] and len(p["order"])==72
 column,leaf=old["fresh_modules"]
 assert column=="P196.N228ClosingPrefix85.Phase75TailResidualColumns"
 assert leaf=="P196.N228ClosingPrefix85.Phase75ResidualFramePeeling" and p["fresh_modules"]==[leaf]
 accepted,rejected=out["accepted"],out["rejected"]
 assert act["fresh"]==[accepted,rejected] and act["accepted_fresh"]==1 and act["failed_module"]==leaf
 assert accepted["module"]==column and accepted["returncode"]==0 and accepted["wall_timeout"] is False and accepted["error"] is None
 assert accepted["output"] is not None and out["accepted_audits"]==act["accepted_audits"]==2
 assert set(out["accepted_axioms"])<=set(p["allowed_axioms"])
 assert rejected["module"]==leaf and rejected["returncode"]==1 and rejected["wall_timeout"] is False and rejected["error"] is None and rejected["output"] is None
 assert out["no_core_acceptance"] is True
 assert same_pin(ret["source"],accepted["source"]) and same_pin(ret["object"],accepted["output"])
 assert same_pin(ret["rejected_source"],rejected["source"]) and same_pin(ret["failure_log"],rejected["log"])
 assert same_pin(out["object_pack"],ret["pack"]) and same_pin(out["compressed"],ret["compressed"])
 assert same_pin(accepted["source"],old["sources"][column]["pin"]) and same_pin(rejected["source"],old["sources"][leaf]["pin"])
 assert p["order"][:70]==list(old["cached_objects"]) and set(p["cached_objects"])==set(p["order"][:71])
 for module in p["order"][:70]:
  assert p["sources"][module]==old["sources"][module]
  assert same_pin(p["cached_objects"][module],old["cached_objects"][module])
 expected_column=dict(old["sources"][column]);expected_column["kind"]="checked_local_dependency"
 assert p["sources"][column]==expected_column
 assert same_pin(p["cached_objects"][column],accepted["output"]) and column not in p["fresh_modules"]
 replacement=p["reviewed_source_replacements"]
 assert len(replacement)==1 and replacement[0]["module"]==leaf and replacement[0]["prior_kernel_status"]=="FAILED_LEAN1"
 assert same_pin(replacement[0]["before"],latest_failed["source"]) and same_pin(replacement[0]["after"],p["sources"][leaf]["pin"])
 assert replacement[0]["before"]["git_blob"]!=replacement[0]["after"]["git_blob"]
 expected_leaf=dict(old["sources"][leaf]);expected_leaf["pin"]=replacement[0]["after"]
 assert p["sources"][leaf]==expected_leaf and p["sources"][leaf]["imports"]==[column]
 assert p["module_audits"]=={leaf:old["module_audits"][leaf]} and p["module_markers"]=={leaf:old["module_markers"][leaf]}
 assert p["module_original_Q_counts"]=={leaf:0} and p["audit_count"]==9 and p["completion_marker_count"]==1 and p["original_Q_endpoint_count"]==0
 assert p["source_proof_changes"]==0 and p["new_mathematical_credit_for_reconstruction"]==0
 assert p["limits"]==old["limits"] and p["allowed_axioms"]==old["allowed_axioms"] and p["compiler_executable"]==old["compiler_executable"]
 assert same_pin(old["controls"]["cache_pack_index.json"],identity(old_index_raw))
 assert global_index["selected_object_count"]==len(global_index["objects"])==ret["new_objects"]==127
 assert global_index["pack_count"]==len(global_index["packs"])==ret["new_packs"]==70
 assert p["global_retained_cache"]["objects"]==127 and p["global_retained_cache"]["packs"]==70
 assert same_pin(p["global_retained_cache"]["authority"],identity(ret_raw)) and same_pin(p["global_retained_cache"]["index"],identity(global_raw))
 assert same_pin(p["cache_authority"]["checked_local_dependency"],identity(out_raw))
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==71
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
 assert p["selected_source_count"]==72 and p["selected_checked_parents"]==71
 assert selected["order"]==p["selected_modules"]==[m for m in p["order"] if m not in p["cache_only_modules"]]
 assert len(selected["sources"])==72 and set(selected["sources"])==set(selected["order"])
 assert selected["counts"]=={"sources":72,"accepted_dependencies":70,"locally_checked_dependencies":1,"new_uncompiled":1}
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
 assert index["pack_count"]==5 and index["selected_object_count"]==71
 assert len(index["packs"])==5 and len(index["objects"])==71
 assert [r["module"] for r in index["objects"]]==p["order"][:71]
 assert len({r["module"] for r in index["objects"]})==71 and len({r["id"] for r in index["packs"]})==5
 assert same_pin(index["prior_index"],identity(old_index_raw)) and same_pin(index["current_global_index"],identity(global_raw))
 assert index["objects"][:70]==old_index["objects"] and index["packs"][:4]==old_index["packs"]
 assert index["objects"]==[r for r in global_index["objects"] if r["module"] in p["cached_objects"]]
 assert index["packs"]==[r for r in global_index["packs"] if r["id"] in {x["pack_id"] for x in index["objects"]}]
 assert [r["id"] for r in index["packs"]]==[1,2,3,4,70]
 assert all(r["source_kind"]=="accepted_dependency" for r in index["objects"][:70])
 added=index["objects"][-1];added_pack=index["packs"][-1]
 assert added["module"]==column and added["source_kind"]=="checked_frame_pair_ci02_dependency"
 assert same_pin(added["source"],accepted["source"]) and same_pin(added["object"],accepted["output"])
 assert same_pin(added_pack["pin"],out["object_pack"]) and same_pin(added["compressed_pin"],out["compressed"])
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":71,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
