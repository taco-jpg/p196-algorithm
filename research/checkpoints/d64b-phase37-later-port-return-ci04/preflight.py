#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-phase37-later-port-return-ci04"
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
 assert p["cache_count"]==122 and len(p["fresh_modules"])==4
 assert len(p["order"])==122+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 prior=json.loads((bundle/"ci05_outcome.json").read_bytes())
 assert prior["status"]=="SIX_NEW_SOURCES_LEAN0_TWELVE_CLEAN_AUDITS_SIX_ORIGINAL_Q_ENDPOINTS"
 assert prior["candidate"]==p["cache_success_base"]["commit"]
 assert prior["compiler_invocations"]==6 and len(prior["results"])==6
 assert prior["dependency_rebuilds"]==0 and prior["new_axiom_audits"]==12 and prior["new_original_Q_endpoints"]==6
 assert prior["cached_objects_now"]==104 and prior["cache_packs_now"]==46
 for offset,known in enumerate(prior["results"]):
  assert known["module"]==p["order"][98+offset]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][known["module"]]["pin"])
  assert same_pin(known["output"],p["cached_objects"][known["module"]])
 aligned_input_raw=(bundle/"aligned_cache_input.json").read_bytes();aligned_input=json.loads(aligned_input_raw)
 aligned_outcome=json.loads((bundle/"aligned_cache_outcome.json").read_bytes())
 aligned_index_raw=(bundle/"aligned_cache_index.json").read_bytes();aligned_index=json.loads(aligned_index_raw)
 assert aligned_outcome["status"]=="TWO_NEW_SOURCES_LEAN0_SIX_CLEAN_AUDITS_TWO_ORIGINAL_Q_ENDPOINTS"
 assert aligned_outcome["cached_objects_now"]==134 and aligned_outcome["actual_checks_passed"]==313
 assert same_pin(aligned_outcome["input"],identity(aligned_input_raw))
 assert same_pin(aligned_input["controls"]["cache_pack_index.json"],identity(aligned_index_raw))
 module=p["aligned_cache_module"]
 assert module=="P196.N228ClosingPrefix85.AlignedPortTerminals" and module==p["order"][106]
 assert same_pin(aligned_input["sources"][module]["pin"],p["sources"][module]["pin"])
 assert same_pin(aligned_input["cached_objects"][module],p["cached_objects"][module])
 aligned_row=next(r for r in aligned_index["objects"] if r["module"]==module)
 assert same_pin(aligned_row["source"],p["sources"][module]["pin"]) and same_pin(aligned_row["object"],p["cached_objects"][module])
 aligned_pack=next(r for r in aligned_index["packs"] if r["id"]==aligned_row["pack_id"])
 assert same_pin(aligned_pack["pin"],p["aligned_object_pack"])
 assert aligned_row["selector"]==["objects",0] and aligned_row["encoding"]=="gzip-base64"
 no87=json.loads((bundle/"history/no87_ci02_outcome.json").read_bytes())
 no87_ret=json.loads((bundle/"history/no87_ci02_retention.json").read_bytes())
 assert no87["status"]=="ONE_REPAIRED_SOURCE_LEAN0_TWO_CLEAN_AUDITS_ONE_ORIGINAL_Q_ENDPOINT"
 assert no87["candidate"]==p["no87_success_base"]["commit"] and no87["tree"]==p["no87_success_base"]["tree"]
 assert no87["compiler_invocations"]==1 and len(no87["results"])==1 and no87["dependency_rebuilds"]==0
 assert no87["new_axiom_audits"]==2 and no87["new_original_Q_endpoints"]==1
 assert no87["old_cached_objects"]==104 and no87["old_pack_count"]==46
 assert no87["cached_objects_now"]==105 and no87["cache_packs_now"]==47
 known=no87["results"][0];module=known["module"]
 assert module==p["no87_cache_module"]==p["order"][104]
 assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
 assert same_pin(known["source"],p["sources"][module]["pin"]) and same_pin(known["output"],p["cached_objects"][module])
 assert same_pin(known["source"],no87_ret["source"]) and same_pin(known["output"],no87_ret["object"]) and same_pin(known["log"],no87_ret["full_compiler_log"])
 assert same_pin(no87["manifest"],no87_ret["manifest"]) and same_pin(no87["complete_records"],no87_ret["complete_records"])
 assert no87_ret["new_files_complete"]==1 and no87_ret["full_object_json_retained"] is True and no87_ret["base64_complete"] is True
 assert no87_ret["old_objects_reused"]==104 and no87_ret["old_packs_reused"]==46
 assert len(no87_ret["complete_object_files"])==1
 kept=no87_ret["complete_object_files"][0]
 assert same_pin(kept["pin"],p["no87_object_pack"]) and same_pin(kept["source"],known["source"]) and same_pin(kept["object"],known["output"])
 assert kept["parts"]==1 and same_pin(no87["new_object_files"][0]["record"]["pin"],kept["pin"])
 assert len(no87["axiom_audits"])==2 and {r["name"] for r in no87["axiom_audits"]}==set(p["prior_no87_audits"])
 assert all(set(r["axioms"])<=set(p["allowed_axioms"]) for r in no87["axiom_audits"])
 assert no87["source_peer"]["git_blob"]=="50e24ca8db3db1d76a368e9d71e2dba2b1e737c3"
 assert no87["failed_predecessor"]["source"]["git_blob"]==p["failed_No87_source"]["git_blob"]=="0b990087f6e3e1d558512e4b9de4db7176e12e06"
 assert p["sources"][module]["pin"]["git_blob"]=="82074d26e581d3706ec19e11fe8cfaaa1f809b67"
 prior=json.loads((bundle/"ci06_outcome.json").read_bytes())
 retained=json.loads((bundle/"ci06_retention.json").read_bytes())
 manifest_raw=(bundle/"ci06_manifest.json").read_bytes();manifest=json.loads(manifest_raw)
 assert prior["status"]=="THREE_NEW_SOURCES_LEAN0_SIX_CLEAN_AUDITS_THREE_ORIGINAL_Q_PHASE75_WALL_TIMEOUT"
 assert prior["candidate"]==p["boundary37_success_base"]["commit"] and prior["tree"]==p["boundary37_success_base"]["tree"]
 assert prior["compiler_invocations"]==4 and len(prior["results"])==4
 assert prior["cached_objects_now"]==107 and prior["cache_packs_now"]==54
 assert prior["dependency_rebuilds"]==0 and prior["new_axiom_audits"]==6 and prior["new_original_Q_endpoints"]==3
 assert same_pin(prior["retention"],identity((bundle/"ci06_retention.json").read_bytes()))
 assert same_pin(prior["manifest"],identity(manifest_raw)) and same_pin(retained["manifest"],identity(manifest_raw))
 assert retained["prior_objects"]==104 and retained["prior_packs"]==46
 assert retained["total_objects"]==107 and retained["total_packs"]==54 and retained["failed_object_retained"] is False
 assert manifest["result"]["status"]=="STOPPED_AT_FIRST_FAILURE" and manifest["result"]["compiler_invocations"]==4
 known_rows={r["module"]:r for r in manifest["result"]["results"]}
 assert len(known_rows)==108
 for module in p["order"][:104]:
  known=known_rows[module]
  assert known["status"] in ("REUSED_EXACT_ACCEPTED_OBJECT","REUSED_EXACT_CHECKED_OBJECT")
  assert known["source_compiler_invocations"]==0
  assert same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(known["output"],p["cached_objects"][module])
 assert prior["successful_modules"]==p["prior_ci06_successful_modules"]
 assert prior["successful_modules"][0]==p["boundary37_cache_module"]==p["order"][105]
 assert p["excluded_ci06_successful_modules"]==prior["successful_modules"][1:]
 assert all(m not in p["sources"] and m not in p["cached_objects"] for m in p["excluded_ci06_successful_modules"])
 for known in prior["results"][:1]:
  module=known["module"]
  assert known==known_rows[module] and known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(known["output"],p["cached_objects"][module])
  kept=next(r for r in retained["new_objects"] if r["module"]==module)
  assert same_pin(kept["source"],known["source"]) and same_pin(kept["object"],known["output"]) and same_pin(kept["log"],known["log"])
  logs=[v for path,v in manifest["full_compiler_logs"].items() if path.endswith(module+".log")]
  assert len(logs)==1;log=logs[0];exact(log.encode(),known["log"])
  audit_rows=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
  audit_free=re.findall(r"'([^']+)' does not depend on any axioms",log)
  names=[name for name,_ in audit_rows]+audit_free
  assert len(names)==len(p["prior_ci06_audits"][module]) and set(names)==set(p["prior_ci06_audits"][module])
  assert "sorryAx" not in log and all(set(v.strip() for v in namestr.split(",") if v.strip())<=set(p["allowed_axioms"]) for _,namestr in audit_rows)
  assert all(marker in log for marker in p["prior_ci06_markers"][module])
 failed=prior["results"][3]
 assert failed==known_rows[failed["module"]] and failed["module"]==p["failed_monolith_module"]==prior["failed_module"]
 assert failed["returncode"]==-9 and failed["wall_timeout"] is True and failed["output"] is None and failed["log"]["bytes"]==0
 assert failed["module"] not in p["sources"] and failed["module"] not in p["cached_objects"]
 assert prior["unattempted_modules"]==p["prior_unattempted_modules"]
 assert all(module not in p["sources"] and module not in p["cached_objects"] for module in p["prior_unattempted_modules"])
 # The 108 completed rows include failed75. Only Boundary37 is reused from the three new successes here.
 # The 104 older cache objects and the separate repaired No87 success have their own exact guards.
 terminal_raw=(bundle/"terminal_ci02_outcome.json").read_bytes();terminal=json.loads(terminal_raw)
 terminal_ret_raw=(bundle/"terminal_ci02_retention.json").read_bytes();terminal_ret=json.loads(terminal_ret_raw)
 assert same_pin(identity(terminal_raw),p["previous_TerminalCI02_outcome"])
 assert same_pin(identity(terminal_ret_raw),p["TerminalCI02_pack_retention"])
 assert terminal["status"]=="FIVE_TERMINAL_CHAIN_SOURCES_LEAN0_ELEVEN_CLEAN_AUDITS_FIVE_ORIGINAL_Q_ENDPOINTS"
 assert terminal["candidate"]==p["terminal_success_base"]["commit"] and terminal["tree"]==p["terminal_success_base"]["tree"]
 assert terminal["compiler_invocations"]==5 and len(terminal["results"])==5 and terminal["dependency_rebuilds"]==0
 assert terminal["known_success_reconstructions"]==0 and terminal["new_axiom_audits"]==11 and terminal["new_original_Q_endpoints"]==5
 assert terminal["cached_objects_now"]==112 and terminal["cache_packs_now"]==54
 assert terminal["failed_module"] is None and terminal["unattempted_modules"]==[]
 assert terminal["successful_modules"]==p["terminal_cached_modules"]==p["order"][107:112]
 assert same_pin(terminal["retention"],identity(terminal_ret_raw))
 assert same_pin(terminal["manifest"],terminal_ret["manifest"]) and same_pin(terminal["complete_records"],terminal_ret["complete_records"])
 assert terminal_ret["old_objects_reused"]==107 and terminal_ret["old_packs_reused"]==49
 assert terminal_ret["cached_objects_now"]==112 and terminal_ret["cache_packs_now"]==54
 assert len(terminal_ret["new_objects"])==5 and len(terminal_ret["files"])==5 and terminal_ret["new_packs"]==5
 assert len(terminal["axiom_audits"])==11
 assert [r["name"] for r in terminal["axiom_audits"]]==p["prior_terminal_audits"]
 assert all(set(r["axioms"])<=set(p["allowed_axioms"]) for r in terminal["axiom_audits"])
 for offset,known in enumerate(terminal["results"]):
  module=known["module"];assert module==p["order"][107+offset]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][module]["pin"]) and same_pin(known["output"],p["cached_objects"][module])
  kept=terminal_ret["new_objects"][offset];packed=terminal_ret["files"][offset];original=terminal["new_object_files"][offset]
  assert kept["module"]==packed["module"]==original["module"]==module
  assert same_pin(kept["source"],known["source"]) and same_pin(kept["object"],known["output"]) and same_pin(kept["log"],known["log"])
  assert packed["full_git_blob_exists"] is True and packed["full_body_retained"] is True
  assert same_pin(packed["pin"],p["terminal_object_files"][module]) and same_pin(packed["pin"],original["record"]["pin"])
  assert same_pin(packed["compressed"],original["compressed"]) and packed["selector"]==[]
  assert same_pin(original["source"],known["source"]) and same_pin(original["object"],known["output"])
  assert original["part"]==1 and original["parts"]==1 and original["audit_passed"] is True and original["dependency_rebuild"] is False
 # All prior successful leaves, including LaterSix, are restored; seam and three continuation modules are fresh.
 assert p["new_mathematical_credit_for_reconstruction"]==0
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==122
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
 assert p["selected_source_count"]==100 and p["selected_checked_parents"]==96
 assert selected["order"]==p["selected_modules"]==[m for m in p["order"] if m not in p["cache_only_modules"]]
 assert len(selected["sources"])==100 and set(selected["sources"])==set(selected["order"])
 assert selected["counts"]=={"sources":100,"accepted_dependencies":73,"locally_checked_dependencies":23,"new_uncompiled":4}
 assert len(p["cache_only_modules"])==26
 assert all(m in p["cached_objects"] and m not in p["fresh_modules"] for m in p["cache_only_modules"])
 assert all(m in p["selected_modules"] for m in p["fresh_modules"])
 for module in selected["order"]:
  assert same_pin(selected["sources"][module]["pin"],p["sources"][module]["pin"])
  assert selected["sources"][module]["imports"]==p["sources"][module]["imports"]
 additional_specs=(
  ("prefix89","P196.N228ClosingPrefix85.Phase37EightNineThirdSources","ONE_NEW_SOURCE_LEAN0_THREE_CLEAN_AUDITS_ONE_ORIGINAL_Q_ENDPOINT",3,104,46,105,47),
  ("two_values","P196.N228ClosingPrefix85.Phase37EightNineTwoValues","REPAIRED_TWOVALUES_LEAN0_TWO_CLEAN_AUDITS_ONE_ORIGINAL_Q_ENDPOINT",2,108,50,109,51))
 assert p["additional_cached_modules"]==[r[1] for r in additional_specs]==p["order"][112:114]
 for label,module,status,audit_count,old_objects,old_packs,total_objects,total_packs in additional_specs:
  cfg=p["additional_cache_success"][label]
  prior_raw=(bundle/(label+"_outcome.json")).read_bytes();prior=json.loads(prior_raw)
  kept_raw=(bundle/(label+"_retention.json")).read_bytes();kept=json.loads(kept_raw)
  assert same_pin(identity(prior_raw),cfg["outcome"]) and same_pin(identity(kept_raw),cfg["retention"])
  assert prior["status"]==status and prior["candidate"]==cfg["success_base"]["commit"] and prior["tree"]==cfg["success_base"]["tree"]
  assert kept["candidate"]==prior["candidate"] and kept["run_id"]==prior["run_id"]==cfg["run_id"] and kept["job_id"]==prior["job_id"]==cfg["job_id"]
  assert prior["compiler_invocations"]==1 and len(prior["results"])==1 and prior["dependency_rebuilds"]==0 and prior["known_success_reconstructions"]==0
  assert prior["new_axiom_audits"]==audit_count and prior["new_original_Q_endpoints"]==1
  assert prior["cached_objects_now"]==kept["cached_objects_now"]==total_objects and prior["cache_packs_now"]==kept["cache_packs_now"]==total_packs
  assert kept["old_objects_reused"]==old_objects and kept["old_packs_reused"]==old_packs
  assert same_pin(prior["manifest"],kept["manifest"]) and same_pin(prior["complete_records"],kept["complete_records"])
  known=prior["results"][0]
  assert known["module"]==cfg["module"]==module and module in p["cached_objects"] and module not in p["fresh_modules"]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],cfg["source"]) and same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(known["output"],cfg["object"]) and same_pin(known["output"],p["cached_objects"][module])
  assert len(prior["axiom_audits"])==audit_count and [r["name"] for r in prior["axiom_audits"]]==cfg["audits"]
  assert all(set(r["axioms"])<=set(p["allowed_axioms"]) for r in prior["axiom_audits"])
  if label=="prefix89":
   assert same_pin(kept["whole_json_created_and_retained"],cfg["object_pack"]) and kept["full_object_json_retained"] is True and kept["base64_complete"] is True
   assert same_pin(kept["source"],known["source"]) and same_pin(kept["object"],known["output"])
   files=kept["complete_object_files"];assert len(files)==1
   packed=files[0]
   assert same_pin(packed["source"],known["source"]) and same_pin(packed["object"],known["output"]) and packed["parts"]==1
  else:
   assert same_pin(prior["retention"],identity(kept_raw)) and prior["failed_module"] is None and prior["unattempted_modules"]==[]
   assert len(kept["new_objects"])==1 and kept["new_packs"]==1 and len(kept["files"])==1
   kept_object=kept["new_objects"][0];packed=kept["files"][0]
   assert kept_object["module"]==packed["module"]==module
   assert same_pin(kept_object["source"],known["source"]) and same_pin(kept_object["object"],known["output"]) and same_pin(kept_object["log"],known["log"])
   assert packed["full_git_blob_exists"] is True and packed["full_body_retained"] is True and packed["selector"]==[]
  assert same_pin(packed["pin"],cfg["object_pack"]) and same_pin(packed["compressed"],cfg["compressed"])
 # Prefix89 and TwoValues are checked cache entries; the two current fresh modules are specified by the exact input.
 # Bind the consumed failure separately from every successful cache authority.
 failed_raw=(bundle/"history/fourth89_ci01/actual_outcome.json").read_bytes();failed=json.loads(failed_raw)
 retained_raw=(bundle/"history/fourth89_ci01/actual_retention.json").read_bytes();retained=json.loads(retained_raw)
 assert same_pin(identity(failed_raw),p["previous_Fourth89_CI01_outcome"])
 assert same_pin(identity(retained_raw),p["previous_Fourth89_CI01_retention"]) and same_pin(failed["retention"],identity(retained_raw))
 assert failed["status"]=="LEAN1_TWO_NO_PROGRESS_SIMP_COMMANDS"
 assert failed["candidate"]==retained["candidate"]==p["historical_fourth89_ci01_base"]["commit"] and failed["tree"]==p["historical_fourth89_ci01_base"]["tree"]
 assert failed["branch"]=="research/d64b-phase37-fourth89-ci01"
 assert failed["run_id"]==retained["run_id"]==52112733245 and failed["job_id"]==retained["job_id"]==161139258473
 assert failed["module"]==retained["failed_module"]==p["historical_fourth89_module"]
 assert failed["returncode"]==retained["returncode"]==1 and retained["wall_timeout"] is False and retained["output"] is None
 assert failed["accepted_new_math"]==failed["new_objects"]==retained["accepted_new_sources"]==retained["accepted_new_audits"]==0
 assert failed["unattempted"]==retained["unattempted"]==[] and retained["new_object_files"]==[]
 assert failed["cache_objects"]==retained["cache_objects_retained"]==114
 assert failed["cache_packs"]==retained["cache_packs_retained"]==56
 assert same_pin(failed["source"],p["failed_Fourth89_source"]) and same_pin(retained["source"],p["failed_Fourth89_source"])
 assert not same_pin(p["failed_Fourth89_source"],p["historical_repaired_fourth89_source"])
 assert same_pin(failed["repair_source"],p["historical_repaired_fourth89_source"])
 assert same_pin(failed["repair_packet"],p["historical_fourth89_repair_packet"]) and same_pin(failed["repair_delta"],p["historical_fourth89_repair_delta"])
 assert [(e["line"],e["column"],e["message"]) for e in failed["errors"]]==[(114,6,"simp made no progress"),(122,6,"simp made no progress")]
 assert retained["failed_lines"]==[114,122] and retained["failed_audits"]==2
 exact((bundle/"history/fourth89_ci01/compiler.log").read_bytes(),failed["compiler_log"])
 # Successful TerminalCI02, Prefix89 and TwoValues cache guards above remain byte-for-byte unchanged.
 parent_success_raw=(bundle/"history/seven_rows_ci02/actual_outcome.json").read_bytes();parent_success=json.loads(parent_success_raw)
 parent_retained_raw=(bundle/"history/seven_rows_ci02/actual_retention.json").read_bytes();parent_retained=json.loads(parent_retained_raw)
 assert same_pin(identity(parent_success_raw),p["previous_SevenRowsCI02_outcome"]) and same_pin(identity(parent_retained_raw),p["previous_SevenRowsCI02_retention"])
 assert parent_success["status"]=="SOURCE_LEAN0_TWO_CLEAN_AXIOM_AUDITS_ONE_ORIGINAL_Q"
 assert parent_success["candidate"]==parent_retained["candidate"]==p["seven_rows_cache_base"]["commit"] and parent_success["tree"]==p["seven_rows_cache_base"]["tree"]
 assert parent_success["cached_objects_now"]==115 and parent_success["cache_packs_now"]==57
 assert parent_retained["old_objects_reused"]==114 and parent_retained["old_packs_reused"]==56
 assert len(parent_retained["new_objects"])==1 and len(parent_retained["files"])==1
 excluded=parent_retained["new_objects"][0]
 assert excluded["module"]==p["historical_fourth89_module"] and excluded["module"] not in p["sources"] and excluded["module"] not in p["cached_objects"]
 assert same_pin(excluded["source"],p["historical_repaired_fourth89_source"]) and same_pin(excluded["object"],p["excluded_seven_rows_object"])
 assert same_pin(parent_retained["files"][0]["pin"],p["excluded_seven_rows_pack"])
 partial_pair=json.loads((bundle/"history/forward_backward_ci01/actual_outcome.json").read_bytes())
 pair_retained=json.loads((bundle/"history/forward_backward_ci01/actual_retention.json").read_bytes())
 pair_manifest=json.loads((bundle/"history/forward_backward_ci01/actual_manifest.json").read_bytes())
 pair_added=json.loads((bundle/"forward_pair_success_authority.json").read_bytes())
 assert partial_pair["candidate"]==p["forward_pair_cache_base"]["commit"] and partial_pair["tree"]==p["forward_pair_cache_base"]["tree"]
 assert partial_pair["status"]=="ONE_NEW_SOURCE_LEAN0_TWO_CLEAN_AUDITS_ONE_ORIGINAL_Q_BACKWARD_OOM"
 assert partial_pair["cached_objects_now"]==110 and partial_pair["cache_packs_now"]==52
 assert partial_pair["audits_passed"]==2 and partial_pair["original_Q_endpoints"]==1 and partial_pair["accepted_new_objects"]==1
 assert partial_pair["dependency_rebuilds"]==0 and partial_pair["compiler_replays"]==0
 assert len(partial_pair["successful_files"])==1 and len(partial_pair["failed_modules"])==1
 assert pair_manifest["candidate"]==partial_pair["candidate"] and str(pair_manifest["run_id"])==str(partial_pair["run_id"])
 assert pair_manifest["result"]["status"]=="STOPPED_AT_FIRST_FAILURE" and pair_manifest["result"]["compiler_invocations"]==2
 assert pair_retained["candidate"]==partial_pair["candidate"] and pair_retained["run_id"]==partial_pair["run_id"] and pair_retained["job_id"]==partial_pair["job_id"]
 assert pair_retained["old_objects_reused"]==109 and pair_retained["old_packs_reused"]==51
 assert len(pair_retained["new_objects"])==1 and len(pair_retained["files"])==1 and pair_retained["unattempted"]==[]
 bad=partial_pair["failed_modules"][0]
 assert bad["module"]==p["historical_forward_backward_failed_module"]==p["historical_forward_backward_failed_module"]
 assert bad["returncode"]==1 and bad["wall_timeout"] is False and bad["output"] is None
 assert same_pin(bad["source"],p["prior_failed_BackwardFive_source"])
 assert same_pin(pair_retained["failed_source"],bad["source"]) and pair_retained["failed_object_retained"] is False
 assert pair_added["baseline_objects"]==109 and pair_added["baseline_packs"]==51 and pair_added["current_objects"]==110 and pair_added["current_packs"]==52
 assert len(pair_added["entries"])==1
 addition=pair_added["entries"][0];held=pair_retained["new_objects"][0];packed=pair_retained["files"][0]
 m=addition["module"]
 assert m==p["order"][114] and m not in p["fresh_modules"]
 rows=[r for r in pair_manifest["result"]["results"] if r["module"]==m]
 assert len(rows)==1
 known=rows[0]
 assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
 assert same_pin(known["source"],p["sources"][m]["pin"]) and same_pin(known["output"],p["cached_objects"][m])
 assert held["module"]==m and same_pin(held["source"],known["source"]) and same_pin(held["object"],known["output"])
 assert partial_pair["successful_files"][0]["module"]==m and same_pin(partial_pair["successful_files"][0]["object"],known["output"])
 assert {x["name"] for x in held["audits"]}==set(p["prior_forward_pair_audits"]) and len(held["audits"])==2
 assert all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in held["audits"])
 assert packed["module"]==m and packed["selector"]==[] and packed["full_git_blob_exists"] is True and packed["full_body_retained"] is True
 assert same_pin(packed["pin"],addition["pack"]) and same_pin(packed["compressed"],addition["compressed"])
 assert same_pin(addition["source"],known["source"]) and same_pin(addition["object"],known["output"])
 # Bind both newly checked Fourth outputs to their single successful parent run.
 fourth_raw=(bundle/"history/fourth_ci01/actual_outcome.json").read_bytes();fourth=json.loads(fourth_raw)
 fourth_ret_raw=(bundle/"history/fourth_ci01/actual_retention.json").read_bytes();fourth_ret=json.loads(fourth_ret_raw)
 fourth_manifest_raw=(bundle/"history/fourth_ci01/actual_manifest.json").read_bytes();fourth_manifest=json.loads(fourth_manifest_raw)
 fourth_input_raw=(bundle/"history/fourth_ci01/ci_input.json").read_bytes();fourth_input=json.loads(fourth_input_raw)
 assert same_pin(identity(fourth_raw),p["previous_FourthCI01_outcome"]) and same_pin(identity(fourth_ret_raw),p["FourthCI01_retention"])
 assert same_pin(identity(fourth_manifest_raw),fourth["manifest"]) and same_pin(identity(fourth_manifest_raw),fourth_ret["manifest"])
 assert same_pin(identity(fourth_input_raw),fourth["input"]) and same_pin(identity(fourth_input_raw),fourth_ret["input"])
 assert fourth["status"]=="LEAN0_ALL_FRESH_SOURCES_CLEAN_AXIOM_AUDITS"
 assert fourth["candidate"]==fourth_ret["candidate"]==p["fourth_success_base"]["commit"]
 assert fourth["tree"]==fourth_ret["tree"]==p["fourth_success_base"]["tree"]
 assert str(fourth_manifest["run_id"])==str(fourth["run_id"])==str(fourth_ret["run_id"])
 assert fourth_manifest["candidate"]==fourth["candidate"]
 assert fourth["accepted_new_objects"]==2 and fourth["audits_passed"]==4 and fourth["original_Q_endpoints"]==2
 assert fourth["cached_objects_now"]==fourth_ret["cached_objects_now"]==117 and fourth["cache_packs_now"]==fourth_ret["cache_packs_now"]==59
 assert fourth_ret["previous_cached_objects"]==115 and fourth_ret["previous_packs"]==57
 assert fourth["dependency_rebuilds"]==fourth["compiler_replays"]==fourth["known_success_reconstructions"]==0
 assert fourth_manifest["result"]["status"]=="LEAN_CHECKED_PHASE37_SIX_EIGHT_FOURTH_AND_MINIMUM"
 assert fourth_manifest["result"]["compiler_invocations"]==2 and fourth_manifest["result"]["cached_dependencies"]==115
 assert p["order"][:117]==fourth_input["order"] and fourth_input["cache_count"]==115
 for m in fourth_input["order"]:
  assert same_pin(fourth_input["sources"][m]["pin"],p["sources"][m]["pin"])
  if m in fourth_input["cached_objects"]:assert same_pin(fourth_input["cached_objects"][m],p["cached_objects"][m])
 assert len(fourth["successful_files"])==len(fourth_ret["accepted"])==len(fourth_manifest["object_files"])==2
 for offset,held in enumerate(fourth_ret["accepted"]):
  m=held["module"];assert m==p["order"][115+offset] and m in p["cached_objects"] and m not in p["fresh_modules"]
  assert m==p["fourth_cached_modules"][offset] and p["sources"][m]["kind"]=="checked_fourth_ci01_dependency"
  rows=[r for r in fourth_manifest["result"]["results"] if r["module"]==m];assert len(rows)==1
  known=rows[0];successful=fourth["successful_files"][offset];packed=fourth_manifest["object_files"][offset]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert successful["module"]==packed["module"]==m
  for source in (known["source"],held["source"],successful["source"],packed["source"]):assert same_pin(source,p["sources"][m]["pin"])
  for obj in (known["output"],held["object"],successful["object"],packed["object"]):assert same_pin(obj,p["cached_objects"][m])
  assert same_pin(known["log"],held["compiler_log"]) and same_pin(known["log"],successful["compiler_log"])
  assert len(held["audits"])==2 and [x["name"] for x in held["audits"]]==p["prior_fourth_audits"][m]
  assert all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in held["audits"])
  assert held["markers"]==p["prior_fourth_markers"][m] and held["original_Q"]==1
  assert len(held["packs"])==1 and packed["part"]==packed["parts"]==1 and packed["audit_passed"] is True and packed["dependency_rebuild"] is False
  assert same_pin(packed["record"]["pin"],held["packs"][0]["pin"]) and same_pin(packed["record"]["pin"],p["fourth_object_files"][m])
  assert len(packed["record"]["parts"])==1 and same_pin(packed["record"]["parts"][0],packed["record"]["pin"])
  assert same_pin(packed["compressed"],held["packs"][0]["compressed"])
 # Bind both Tail/Return outputs to the exact successful cache ancestor, separately from the failed CI01 parent and older Fourth authority.
 tail_raw=(bundle/"history/tail_return_ci01/actual_outcome.json").read_bytes();tail=json.loads(tail_raw)
 tail_ret_raw=(bundle/"history/tail_return_ci01/actual_retention.json").read_bytes();tail_ret=json.loads(tail_ret_raw)
 tail_input_raw=(bundle/"history/tail_return_ci01/ci_input.json").read_bytes();tail_input=json.loads(tail_input_raw)
 assert same_pin(identity(tail_raw),p["previous_TailReturnCI01_outcome"]) and same_pin(identity(tail_ret_raw),p["TailReturnCI01_retention"])
 assert same_pin(identity(tail_input_raw),tail["input"]) and same_pin(identity(tail_input_raw),tail_ret["input"])
 assert tail["status"]=="TWO_NEW_SOURCES_LEAN0_EIGHT_CLEAN_AUDITS_TWO_CONDITIONAL_ORIGINAL_Q_ENDPOINTS"
 assert tail["candidate"]==tail_ret["candidate"]==p["tail_return_success_base"]["commit"]
 assert tail["tree"]==tail_ret["tree"]==p["tail_return_success_base"]["tree"]
 assert str(tail["run_id"])==str(tail_ret["run_id"]) and str(tail["job_id"])==str(tail_ret["job_id"])
 assert same_pin(tail["actual_binding"],tail_ret["actual_binding"]) and tail["actual_checks"]==tail_ret["actual_checks"]==283
 assert tail["successful_files"]==tail["compiler_invocations"]==tail["completion_markers"]==tail["original_Q_endpoints"]==2 and tail["audits_passed"]==8
 assert tail["cached_objects_now"]==tail_ret["cached_objects_now"]==119 and tail["cache_packs_now"]==tail_ret["cache_packs_now"]==61
 assert tail_ret["previous_cached_objects"]==117 and tail_ret["previous_packs"]==59 and tail_ret["added_objects"]==tail_ret["added_packs"]==2
 assert tail["compiler_replays"]==tail["dependency_rebuilds"]==tail_ret["compiler_replays"]==tail_ret["dependency_rebuilds"]==0
 assert tail_ret["full_pack_bodies_read_and_hash_bound"] is True and tail_ret["Root_object_decompressions"]==0
 assert tail["accepted_source_recompilation_prohibited"] is True and tail_ret["accepted_source_recompilation_prohibited"] is True
 assert p["order"][:119]==tail_input["order"] and tail_input["cache_count"]==117
 for m in tail_input["order"]:
  assert same_pin(tail_input["sources"][m]["pin"],p["sources"][m]["pin"])
  if m in tail_input["cached_objects"]:assert same_pin(tail_input["cached_objects"][m],p["cached_objects"][m])
 assert tail["accepted"]==tail_ret["accepted"] and len(tail["accepted"])==2
 for offset,held in enumerate(tail["accepted"]):
  m=held["module"];assert m==p["order"][117+offset] and m==p["tail_return_cached_modules"][offset]
  assert m in p["cached_objects"] and m not in p["fresh_modules"] and p["sources"][m]["kind"]=="checked_tail_return_ci01_dependency"
  assert same_pin(held["source"],p["sources"][m]["pin"]) and same_pin(held["object"],p["cached_objects"][m])
  assert held["returncode"]==0 and held["wall_timeout"] is False and held["error"] is None and held["source_compiler_invocations"]==1
  assert held["source_recompilation_prohibited"] is True and held["original_Q_endpoints"]==1
  assert len(held["audits"])==4 and [x["name"] for x in held["audits"]]==p["prior_tail_return_audits"][m]
  assert all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in held["audits"])
  assert held["markers"]==p["prior_tail_return_markers"][m] and len(held["packs"])==1
  packed=held["packs"][0];assert packed["part"]==packed["parts"]==1 and same_pin(packed["pin"],p["tail_return_object_files"][m])
  assert len(packed["transport_parts"])==1 and same_pin(packed["transport_parts"][0],packed["pin"])
 # Bind the failed CI01 transport context separately from the successful Tail/Return cache.
 failed_raw=(bundle/"history/following_later_ci01/actual_outcome.json").read_bytes();failed=json.loads(failed_raw)
 failed_ret_raw=(bundle/"history/following_later_ci01/actual_retention.json").read_bytes();failed_ret=json.loads(failed_ret_raw)
 failed_records_raw=(bundle/"history/following_later_ci01/complete_records.json").read_bytes();failed_records=json.loads(failed_records_raw)
 assert same_pin(identity(failed_raw),p["previous_FollowingLaterCI01_outcome"]) and same_pin(identity(failed_ret_raw),p["previous_FollowingLaterCI01_retention"])
 assert same_pin(identity(failed_records_raw),p["previous_FollowingLaterCI01_records"])
 assert failed["candidate"]==failed_ret["candidate"]==p["historical_following_later_ci01_base"]["commit"]=="030fbc31ae3a9275bfe4433e54c9a833d4f3e6e0"
 assert failed["tree"]==failed_ret["tree"]==p["historical_following_later_ci01_base"]["tree"]=="34631ea232e4348b95d462bb05f55995357e8ad4"
 assert p["historical_following_later_ci01_base"]["commit"]!=p["tail_return_success_base"]["commit"]
 assert failed["status"]==failed_ret["status"]=="PRECOMPILER_TYPE_ERROR_NO_NEW_OBJECT"
 assert failed["run_id"]==failed_ret["run_id"]==52146811793 and failed["job_id"]==failed_ret["job_id"]==161248264526
 assert failed["compiler_invocations"]==failed_ret["compiler_invocations"]==failed["accepted_Lean_sources"]==failed["cache_increment"]==0
 assert failed["actual_checks"]==failed_ret["actual_checks"]==192 and failed["actual_failures"]==failed_ret["actual_failures"]==0
 assert same_pin(failed["actual_binding"],p["previous_FollowingLaterCI01_actual_binding"]) and same_pin(failed["actual_binding"],failed_ret["actual_binding"])
 assert same_pin(failed["records"],p["previous_FollowingLaterCI01_records"]) and same_pin(failed_ret["records"],failed["records"])
 assert same_pin(failed["input"],p["previous_FollowingLaterCI01_input"]) and same_pin(failed_ret["input"],failed["input"])
 assert failed["prior_cache"]==failed_ret["prior_cache"]=={"objects":119,"logical_packs":61}
 assert failed["unattempted_sources"]==failed_ret["unattempted_sources"]==p["historical_following_later_ci01_sources"]
 assert failed_records["schema"]=="d64b-following-later-ci01-complete-noncontrol-records-v1"
 failure_record=failed_records["records"]["records/runner_exception.json"]
 exact(failure_record["body"].encode(),failure_record["pin"]);assert same_pin(failure_record["pin"],p["previous_FollowingLaterCI01_exception"])
 failure=json.loads(failure_record["body"])
 assert failure==failed["error"]==failed_ret["error"]
 assert failure["status"]=="RUNNER_EXCEPTION" and failure["error_type"]=="TypeError"
 assert failure["error"]=="list indices must be integers or slices, not str" and failure["retries"]==0 and failure["unchanged_replay"] is False
 collection_record=failed_records["records"]["collection_complete.json"];exact(collection_record["body"].encode(),collection_record["pin"])
 collection=json.loads(collection_record["body"])
 assert collection["compiler_invocations"]==collection["new_objects"]==collection["quarantined_objects"]==0
 # Bind the consumed CI02 Lean failure; it supplies ancestry but no accepted object.
 failed2_raw=(bundle/"history/following_later_ci02/actual_outcome.json").read_bytes();failed2=json.loads(failed2_raw)
 failed2_ret_raw=(bundle/"history/following_later_ci02/actual_retention.json").read_bytes();failed2_ret=json.loads(failed2_ret_raw)
 failed2_input_raw=(bundle/"history/following_later_ci02/ci_input.json").read_bytes();failed2_input=json.loads(failed2_input_raw)
 assert same_pin(identity(failed2_raw),p["previous_FollowingLaterCI02_outcome"])
 assert same_pin(identity(failed2_ret_raw),p["previous_FollowingLaterCI02_retention"])
 assert same_pin(identity(failed2_input_raw),p["previous_FollowingLaterCI02_input"])
 assert same_pin(failed2["input"],identity(failed2_input_raw)) and same_pin(failed2_ret["input"],identity(failed2_input_raw))
 assert same_pin(failed2["retention"],identity(failed2_ret_raw))
 assert failed2["status"]==failed2_ret["status"]=="LEAN_FAILURE_FIRST_FRESH_SOURCE_NO_ACCEPTED_NEW_OBJECT"
 assert failed2["candidate"]==failed2_ret["candidate"]==p["historical_following_later_ci02_base"]["commit"]=="d4690c8caa10e7a19ff4366fb89a899c0e271d3f"
 assert failed2["tree"]==failed2_ret["tree"]==p["historical_following_later_ci02_base"]["tree"]=="3635d8559d1c0cd8c667df9b8097106d6ac01417"
 assert failed2["parent"]==failed2_ret["parent"]==p["historical_following_later_ci01_base"]["commit"]
 assert failed2["run_id"]==failed2_ret["run_id"]==52150161225 and failed2["job_id"]==failed2_ret["job_id"]==161258983364
 assert failed2["event"]==failed2_ret["event"]=="push" and failed2["attempt"]==failed2_ret["attempt"]==1
 assert failed2["compiler_invocations"]==failed2_ret["compiler_invocations"]==1
 assert failed2["accepted_Lean_sources"]==failed2_ret["accepted_Lean_sources"]==failed2["accepted_audits"]==failed2_ret["accepted_audits"]==0
 assert failed2["accepted_original_Q_endpoints"]==failed2_ret["accepted_original_Q_endpoints"]==failed2["cache_increment"]==failed2_ret["cache_increment"]==0
 assert failed2["prior_cache"]==failed2_ret["prior_cache"]=={"objects":119,"logical_packs":61}
 assert failed2["actual_effective_checks"]==failed2_ret["actual_effective_checks"]==275
 assert failed2["actual_unresolved_failures"]==failed2_ret["actual_unresolved_failures"]==0
 assert failed2["actual_original_false_observers_retained"]==failed2_ret["actual_original_false_observers_retained"]==46
 assert same_pin(failed2["actual_binding"],failed2_ret["actual_binding"]) and same_pin(failed2["actual_narrow_binding"],failed2_ret["actual_narrow_binding"])
 assert same_pin(failed2["manifest"],failed2_ret["manifest"]) and same_pin(failed2["records"],failed2_ret["records"])
 assert failed2_ret["new_objects"]==[] and same_pin(failed2_ret["prior_cache_authority"],p["TailReturnCI01_retention"])
 assert failed2_input["fresh_modules"]==p["historical_following_later_ci03_fresh_modules"] and failed2_input["order"]==p["order"][:121]
 assert failed2_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:119]} and failed2_input["cache_count"]==119 and failed2_input["cache_pack_count"]==61
 known=failed2["failed_source"];assert known==failed2_ret["failed_source"] and known["module"]==p["historical_following_later_ci03_fresh_modules"][0]
 assert known["returncode"]==1 and known["wall_timeout"] is False and known["error"] is None and known["output"] is None
 assert same_pin(known["source"],failed2_input["sources"][known["module"]]["pin"])
 assert same_pin(known["log"],failed2["failed_log"]) and same_pin(known["log"],failed2_ret["failed_log"])
 assert failed2["failed_audit"]==failed2_ret["failed_audit"] and failed2["failed_audit"]["passed"] is False
 assert failed2["unattempted_sources"]==failed2_ret["unattempted_sources"]=={p["historical_following_later_ci03_fresh_modules"][1]:failed2_input["sources"][p["historical_following_later_ci03_fresh_modules"][1]]["pin"]}
 assert same_pin(failed2["source_repair"],p["current_frame_source_repair"]) and same_pin(failed2_ret["next_source_qualification"],p["current_frame_source_repair"])
 for m in p["historical_following_later_ci03_fresh_modules"]:
  assert same_pin(failed2_input["sources"][m]["pin"],p["historical_following_later_ci02_sources"][m])
  assert failed2_input["sources"][m]["imports"]==p["sources"][m]["imports"] and m not in failed2_input["cached_objects"]
  assert p["sources"][m]["pin"]["git_blob"]!=failed2_input["sources"][m]["pin"]["git_blob"]
 for m in p["order"][:119]:assert failed2_input["sources"][m]==p["sources"][m]
 # CI03 is a partial result: accept FollowingFour only, preserving the LaterPorts failure.
 hist=bundle/"history/following_later_ci03"
 prior3_raw=(hist/"actual_outcome.json").read_bytes();prior3=json.loads(prior3_raw)
 prior3_ret_raw=(hist/"actual_retention.json").read_bytes();prior3_ret=json.loads(prior3_ret_raw)
 prior3_input_raw=(hist/"ci_input.json").read_bytes();prior3_input=json.loads(prior3_input_raw)
 prior3_records_raw=(hist/"complete_records.json").read_bytes();prior3_records=json.loads(prior3_records_raw)
 for b,k in ((prior3_raw,"outcome"),(prior3_ret_raw,"retention"),(prior3_input_raw,"input"),(prior3_records_raw,"records")):exact(b,p["previous_FollowingLaterCI03_"+k])
 assert prior3["status"]=="PARTIAL_SUCCESS_FOLLOWINGFOUR_ACCEPTED_LATERPORTS_REJECTED" and prior3_ret["status"]=="PASS_PARTIAL_SUCCESS_PRESERVED_FOLLOWINGFOUR_ONLY"
 assert prior3["candidate"]==prior3_ret["candidate"]==p["historical_following_later_ci03_base"]["commit"]=="96c9170901451e3d72dd07d8bbc50a5816efec8c"
 assert prior3["tree"]==prior3_ret["tree"]==p["historical_following_later_ci03_base"]["tree"]=="55fb95b5c37526df864be76808943bf4d65f39a6"
 assert prior3["run_id"]==prior3_ret["run_id"]==52156353203 and prior3["job_id"]==prior3_ret["job_id"]==161278836177
 assert prior3["event"]=="push" and prior3["run_attempt"]==1 and prior3["overall_conclusion"]=="failure"
 assert prior3["compiler_invocations"]==prior3_ret["compiler_invocations"]==2
 assert all(prior3[k]==prior3_ret[k]==0 for k in ("dependency_rebuilds","known_success_reconstructions","retries"))
 assert prior3["actual_checks"]==prior3_ret["actual_checks"]==286 and prior3["actual_comparison_invocations"]==1
 assert same_pin(prior3["actual_binding"],prior3_ret["actual_binding"]) and same_pin(prior3["actual_binding"],p["previous_FollowingLaterCI03_actual_binding"])
 assert same_pin(prior3_ret["outcome"],identity(prior3_raw)) and same_pin(prior3["input"],identity(prior3_input_raw)) and same_pin(prior3_ret["input"],identity(prior3_input_raw))
 assert same_pin(prior3["manifest"],prior3_ret["manifest"]) and same_pin(prior3["complete_records"],identity(prior3_records_raw)) and same_pin(prior3_ret["complete_records"],identity(prior3_records_raw))
 assert prior3["cache_objects_before"]==prior3_ret["prior_objects"]==119 and prior3["cache_packs_before"]==prior3_ret["prior_packs"]==61
 assert prior3["cache_objects_after"]==prior3_ret["new_cache_objects"]==120 and prior3["cache_packs_after"]==prior3_ret["new_cache_packs"]==62
 assert prior3_ret["all_prior_objects_preserved_without_rebuild"] is True and prior3_ret["new_object_container_full_readback"] is True
 assert prior3_ret["new_object_decompressions_by_root"]==prior3_ret["new_object_compiler_replays"]==0
 assert prior3_ret["original_consumed_once"] is True and prior3_ret["original_must_not_be_requested_again"] is True
 assert prior3_input["order"]==p["order"][:121] and prior3_input["fresh_modules"]==p["historical_following_later_ci03_fresh_modules"]
 assert prior3_input["cache_count"]==119 and prior3_input["cache_pack_count"]==61
 assert prior3_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:119]}
 for m in p["order"][:119]:assert prior3_input["sources"][m]==p["sources"][m]
 following=p["following_ci03_cached_module"];later=p["historical_following_later_ci03_fresh_modules"][1]
 assert [following,later]==prior3_input["fresh_modules"] and following==p["order"][119] and later==p["order"][120]
 assert following in p["cached_objects"] and following not in p["fresh_modules"] and p["sources"][following]["kind"]=="checked_following_later_ci03_dependency"
 assert later not in prior3_input["cached_objects"] and prior3["failed_module"]==prior3_ret["failed_module"]==later
 assert prior3["successful_sources"]==prior3_ret["successful_sources"]=={following:p["sources"][following]["pin"]}
 assert prior3["successful_results"]==prior3_ret["successful_results"] and len(prior3["successful_results"])==1
 known=prior3["successful_results"][0]
 assert known["module"]==following and known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
 assert same_pin(known["source"],prior3_input["sources"][following]["pin"]) and same_pin(known["source"],p["sources"][following]["pin"]) and same_pin(known["output"],p["cached_objects"][following])
 assert prior3["successful_audits"]==prior3_ret["successful_audits"] and set(prior3["successful_audits"])=={following}
 checked_audit=prior3["successful_audits"][following]
 assert checked_audit["passed"] is True and [x["name"] for x in checked_audit["audits"]]==p["prior_following_ci03_audits"]
 assert len(checked_audit["audits"])==2 and all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in checked_audit["audits"])
 assert checked_audit["expected_markers"]==p["prior_following_ci03_markers"] and len(checked_audit["expected_markers"])==1
 assert prior3["passed_fresh_audits"]==prior3_ret["accepted_fresh_audits"]==2 and prior3["passed_original_Q_endpoints"]==prior3_ret["accepted_original_Q_endpoints"]==1
 assert prior3["new_objects"]==prior3_ret["new_objects"] and len(prior3["new_objects"])==1
 packed=prior3["new_objects"][0]
 assert packed["module"]==following and packed["part"]==packed["parts"]==1 and packed["audit_passed"] is True and packed["dependency_rebuild"] is False
 assert same_pin(packed["source"],known["source"]) and same_pin(packed["object"],known["output"]) and same_pin(packed["record"]["pin"],p["following_ci03_object_pack"])
 assert len(packed["record"]["parts"])==1 and same_pin(packed["record"]["parts"][0],packed["record"]["pin"]) and same_pin(packed["compressed"],p["following_ci03_compressed_pin"])
 assert prior3_ret["new_object_containers"]==[packed["record"]["pin"]]
 failed3=prior3["failed_result"]
 assert failed3==prior3_ret["failed_result"] and failed3["module"]==later and failed3["returncode"]==1 and failed3["wall_timeout"] is False and failed3["error"] is None and failed3["output"] is None
 assert same_pin(failed3["source"],prior3["failed_source"]) and same_pin(failed3["source"],prior3_ret["failed_source"]) and same_pin(failed3["source"],prior3_input["sources"][later]["pin"])
 assert same_pin(failed3["source"],p["historical_following_later_ci03_sources"][later]) and same_pin(failed3["log"],prior3["failed_log"]) and same_pin(failed3["log"],prior3_ret["failed_log"])
 assert prior3["failed_audit"]==prior3_ret["failed_audit"] and prior3["failed_audit"]["passed"] is False and any("sorryAx" in x["axioms"] for x in prior3["failed_audit"]["audits"])
 assert prior3["failed_source_accepted"] is False and prior3_ret["failed_source_accepted"] is False and prior3_ret["failed_object"] is None
 saved_records=prior3_records["records"]
 for stem,expected_result,expected_audit in (("120_"+following,known,checked_audit),("121_"+later,failed3,prior3["failed_audit"])):
  raw_record=saved_records["records/run/"+stem+"_raw_result.json"];audit_record=saved_records["records/run/"+stem+"_audit.json"]
  exact(raw_record["body"].encode(),raw_record["pin"]);exact(audit_record["body"].encode(),audit_record["pin"])
  assert json.loads(raw_record["body"])==expected_result and json.loads(audit_record["body"])==expected_audit
  log_record=saved_records["records/run/"+stem+".log"];exact(log_record["body"].encode(),log_record["pin"]);assert same_pin(log_record["pin"],expected_result["log"])
 result_record=saved_records["records/run/result.json"];exact(result_record["body"].encode(),result_record["pin"]);prior3_result=json.loads(result_record["body"])
 assert prior3_result["status"]=="STOPPED_AT_FIRST_FAILURE" and prior3_result["compiler_invocations"]==2 and prior3_result["failed_module"]==later
 assert len(prior3_result["results"])==121 and prior3_result["completed_modules"]==121 and prior3_result["results"][-2:]==[known,failed3]
 for row,m in zip(prior3_result["results"][:119],p["order"][:119]):
  assert row["module"]==m and row["status"]==("REUSED_EXACT_ACCEPTED_OBJECT" if p["sources"][m]["kind"]=="accepted_dependency" else "REUSED_EXACT_CHECKED_OBJECT") and row["source_compiler_invocations"]==0
  assert same_pin(row["source"],p["sources"][m]["pin"]) and same_pin(row["output"],p["cached_objects"][m])
 repair_raw=(bundle/"source_packets/later_ports_rfl_repair.json").read_bytes();repair=json.loads(repair_raw)
 exact(repair_raw,p["current_laterports_rfl_repair"])
 assert repair["module"]==later and same_pin(repair["old_source"],failed3["source"]) and same_pin(repair["source"],p["sources"][later]["pin"])
 assert same_pin(identity(repair["source_body"].encode()),p["sources"][later]["pin"]) and repair["source_compiled"] is False
 assert p["sources"][later]["pin"]["git_blob"]!=failed3["source"]["git_blob"] and p["sources"][later]["imports"]==prior3_input["sources"][later]["imports"]
 # Historical CI01 partial acceptance remains exact: LaterPorts accepted, the older LaterSix source rejected.
 hist4=bundle/"history/later_port_return_ci01"
 prior4_raw=(hist4/"actual_outcome.json").read_bytes();prior4=json.loads(prior4_raw)
 prior4_ret_raw=(hist4/"actual_retention.json").read_bytes();prior4_ret=json.loads(prior4_ret_raw)
 prior4_actual_raw=(hist4/"actual_binding.json").read_bytes();prior4_actual=json.loads(prior4_actual_raw)
 prior4_input_raw=(hist4/"ci_input.json").read_bytes();prior4_input=json.loads(prior4_input_raw)
 prior4_index_raw=(hist4/"cache_pack_index.json").read_bytes();prior4_index=json.loads(prior4_index_raw)
 prior4_log_raw=(hist4/"failed_later_six.log").read_bytes()
 for b,k in ((prior4_raw,"outcome"),(prior4_ret_raw,"retention"),(prior4_actual_raw,"actual_binding"),(prior4_input_raw,"input"),(prior4_index_raw,"cache_index"),(prior4_log_raw,"failed_log")):exact(b,p["previous_LaterPortReturnCI01_"+k])
 assert prior4["status"]=="PARTIAL_SUCCESS_LATERPORTS_ACCEPTED_LATERSIX_REJECTED"
 assert prior4_ret["status"]=="EXACT_PARTIAL_SUCCESS_RETAINED_NO_REPLAY"
 assert prior4["candidate"]==prior4_ret["candidate"]==p["historical_later_port_return_ci01_base"]["commit"]=="ac981f684828b9d2603d2784c6732517d6e3cf63"
 assert prior4["tree"]==prior4_ret["tree"]==p["historical_later_port_return_ci01_base"]["tree"]=="fc8151e42b782be4794511086a69382678fb4e93"
 assert prior4["run_id"]==prior4_ret["run_id"]==52162973002 and prior4["job_id"]==prior4_ret["job_id"]==161299996320
 assert prior4["event"]=="push" and prior4["run_attempt"]==1 and prior4["overall_conclusion"]=="failure"
 assert prior4["compiler_invocations"]==prior4_ret["compiler_invocations"]==2
 assert all(prior4[k]==prior4_ret[k]==0 for k in ("dependency_rebuilds","known_success_reconstructions","retries"))
 assert prior4["actual_checks"]==prior4_ret["actual_checks"]==prior4_actual["checks_passed"]==291
 assert prior4_actual["status"]=="PASS_EXACT_PARTIAL_ACTUAL_RUN" and prior4_actual["checks_failed"]==[]
 assert same_pin(prior4["actual_binding"],identity(prior4_actual_raw)) and same_pin(prior4_ret["actual_binding"],identity(prior4_actual_raw))
 assert same_pin(prior4_ret["outcome"],identity(prior4_raw)) and same_pin(prior4["input"],identity(prior4_input_raw)) and same_pin(prior4_ret["input"],identity(prior4_input_raw))
 assert same_pin(prior4["manifest"],prior4_ret["manifest"]) and same_pin(prior4["complete_records"],prior4_ret["complete_records"])
 assert prior4["cache_objects_before"]==prior4_ret["prior_objects"]==120 and prior4["cache_packs_before"]==prior4_ret["prior_packs"]==62
 assert prior4["cache_objects_after"]==prior4_ret["new_cache_objects"]==121 and prior4["cache_packs_after"]==prior4_ret["new_cache_packs"]==63
 assert prior4_ret["all_prior_objects_preserved_without_rebuild"] is True and prior4_ret["new_object_container_full_readback"] is True
 assert prior4_ret["new_object_decompressions_by_root"]==prior4_ret["new_object_compiler_replays"]==0
 assert prior4_ret["original_consumed_once"] is True and prior4_ret["original_must_not_be_requested_again"] is True
 assert same_pin(prior4_ret["prior_cache_index"],identity(prior4_index_raw)) and same_pin(prior4_input["controls"]["cache_pack_index.json"],identity(prior4_index_raw))
 assert prior4_input["order"]==[m for m in p["order"] if m!=p["paired_seam_module"]] and prior4_input["fresh_modules"]==p["historical_later_port_return_ci01_fresh_modules"]
 assert prior4_input["cache_count"]==120 and prior4_input["cache_pack_count"]==62
 assert prior4_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:120]}
 for m in p["order"][:120]:assert prior4_input["sources"][m]==p["sources"][m]
 accepted4=p["later_ports_ci01_cached_module"];failed4_module=p["later_six_ci02_cached_module"]
 assert accepted4==p["order"][120]==prior4_input["fresh_modules"][0] and failed4_module==p["order"][121]==prior4_input["fresh_modules"][1]
 assert p["historical_later_port_return_ci02_fresh_modules"]==prior4_input["fresh_modules"][1:] and accepted4 not in p["fresh_modules"]
 assert p["sources"][accepted4]["kind"]=="checked_later_port_return_ci01_dependency" and accepted4 in p["cached_objects"]
 assert same_pin(prior4_input["sources"][accepted4]["pin"],p["sources"][accepted4]["pin"]) and prior4_input["sources"][accepted4]["imports"]==p["sources"][accepted4]["imports"]
 for m in p["historical_later_port_return_ci02_fresh_modules"][1:]:assert prior4_input["sources"][m]==p["historical_later_port_return_ci02_source_rows"][m]
 assert prior4["successful_sources"]==prior4_ret["successful_sources"]=={accepted4:p["sources"][accepted4]["pin"]}
 assert prior4["successful_results"]==prior4_ret["successful_results"] and len(prior4["successful_results"])==1
 known4=prior4["successful_results"][0]
 assert known4==prior4_actual["successful"] and known4["module"]==accepted4 and known4["returncode"]==0 and known4["wall_timeout"] is False and known4["error"] is None
 assert same_pin(known4["source"],p["sources"][accepted4]["pin"]) and same_pin(known4["output"],p["cached_objects"][accepted4])
 assert prior4["successful_audits"]==prior4_ret["successful_audits"] and len(prior4["successful_audits"])==1
 audit4=prior4["successful_audits"][0]
 assert audit4["module"]==accepted4 and audit4["passed"] is True and [x["name"] for x in audit4["audits"]]==prior4_input["module_audits"][accepted4]
 assert len(audit4["audits"])==2 and all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in audit4["audits"])
 assert audit4["expected_markers"]==prior4_input["module_markers"][accepted4] and len(audit4["expected_markers"])==1
 assert prior4["passed_fresh_audits"]==prior4_ret["accepted_fresh_audits"]==2 and prior4["passed_original_Q_endpoints"]==prior4_ret["accepted_original_Q_endpoints"]==1
 assert prior4["new_objects"]==prior4_ret["new_objects"] and len(prior4["new_objects"])==1
 packed4=prior4["new_objects"][0]
 assert packed4["module"]==accepted4 and packed4["part"]==packed4["parts"]==1 and packed4["audit_passed"] is True and packed4["dependency_rebuild"] is False
 assert same_pin(packed4["source"],known4["source"]) and same_pin(packed4["object"],known4["output"]) and same_pin(packed4["record"]["pin"],p["later_ports_ci01_object_pack"])
 assert len(packed4["record"]["parts"])==1 and same_pin(packed4["record"]["parts"][0],packed4["record"]["pin"]) and same_pin(packed4["compressed"],p["later_ports_ci01_compressed_pin"])
 assert prior4_ret["new_object_containers"]==[packed4["record"]["pin"]]
 failed4=prior4["failed_result"]
 assert failed4==prior4_ret["failed_result"]==prior4_actual["failed"] and failed4["module"]==failed4_module and failed4["returncode"]==1 and failed4["wall_timeout"] is False and failed4["error"] is None and failed4["output"] is None
 assert same_pin(failed4["source"],prior4["failed_source"]) and same_pin(failed4["source"],prior4_input["sources"][failed4_module]["pin"]) and same_pin(failed4["log"],identity(prior4_log_raw))
 assert prior4["failed_audit"]==prior4_ret["failed_audit"] and prior4["failed_audit"]["passed"] is False and any("sorryAx" in x["axioms"] for x in prior4["failed_audit"]["audits"])
 assert prior4["failed_source_accepted"] is False and prior4_ret["failed_source_accepted"] is False and prior4_ret["failed_object"] is None
 assert prior4["unattempted_sources"]==prior4_ret["unattempted_sources"]==p["historical_later_port_return_ci02_fresh_modules"][1:]
 repair4_raw=(bundle/"source_packets/later_six_repair01.json").read_bytes();repair4=json.loads(repair4_raw)
 exact(repair4_raw,p["current_later_six_repair"])
 assert repair4["module"]==failed4_module and same_pin(repair4["previous_source"],failed4["source"]) and same_pin(repair4["source"],p["sources"][failed4_module]["pin"])
 assert same_pin(identity(repair4["source_body"].encode()),p["sources"][failed4_module]["pin"]) and repair4["source_compiled"] is False
 assert p["sources"][failed4_module]["pin"]["git_blob"]!=failed4["source"]["git_blob"] and p["sources"][failed4_module]["imports"]==prior4_input["sources"][failed4_module]["imports"]
 # No successful source, including FollowingFour, LaterPorts and LaterSix, is recompiled by this run.
 # The immediate parent accepted LaterSix only; its exact object is restored without recompilation.
 hist5=bundle/"history/later_port_return_ci02"
 prior5_raw=(hist5/"actual_outcome.json").read_bytes();prior5=json.loads(prior5_raw)
 prior5_ret_raw=(hist5/"actual_retention.json").read_bytes();prior5_ret=json.loads(prior5_ret_raw)
 prior5_actual_raw=(hist5/"actual_binding.json").read_bytes();prior5_actual=json.loads(prior5_actual_raw)
 prior5_input_raw=(hist5/"ci_input.json").read_bytes();prior5_input=json.loads(prior5_input_raw)
 prior5_index_raw=(hist5/"cache_pack_index.json").read_bytes();prior5_index=json.loads(prior5_index_raw)
 prior5_log_raw=(hist5/"failed_closing_seven.log").read_bytes()
 for b,k in ((prior5_raw,"outcome"),(prior5_ret_raw,"retention"),(prior5_actual_raw,"actual_binding"),(prior5_input_raw,"input"),(prior5_index_raw,"cache_index"),(prior5_log_raw,"failed_log")):exact(b,p["previous_LaterPortReturnCI02_"+k])
 assert prior5["status"]=="PARTIAL_ACCEPTED_LATER_SIX_CLOSING_SEVEN_REJECTED"
 assert prior5_ret["status"]=="RETAIN_122_OBJECTS_64_PACKS_NO_REPLAY"
 assert prior5["candidate"]==prior5_ret["candidate"]==p["historical_later_port_return_ci02_base"]["commit"]=="7157f3dc2a686a1d5d153313ebcf13c7b70bc04d"
 assert prior5["tree"]==prior5_ret["tree"]==p["historical_later_port_return_ci02_base"]["tree"]=="7a5149ad107104ad0f1033e51bcd5f394349f1a0"
 assert prior5["run_id"]==prior5_ret["run_id"]==52169093650 and prior5["job_id"]==prior5_ret["job_id"]==161319696603
 assert prior5["event"]=="push" and prior5["run_attempt"]==1 and prior5["overall_conclusion"]=="failure"
 assert prior5["compiler_invocations"]==prior5_ret["compiler_invocations"]==2
 assert all(prior5[k]==prior5_ret[k]==0 for k in ("dependency_rebuilds","known_success_reconstructions","retries"))
 assert prior5["actual_checks"]==prior5_ret["actual_checks"]==prior5_actual["checks_passed"]==292
 assert prior5_actual["status"]=="PASS_EXACT_PARTIAL_ACTUAL_RUN" and prior5_actual["checks_failed"]==[]
 assert same_pin(prior5["actual_binding"],identity(prior5_actual_raw)) and same_pin(prior5_ret["actual_binding"],identity(prior5_actual_raw))
 assert same_pin(prior5_ret["outcome"],identity(prior5_raw)) and same_pin(prior5["input"],identity(prior5_input_raw)) and same_pin(prior5_ret["input"],identity(prior5_input_raw))
 assert same_pin(prior5["manifest"],prior5_ret["manifest"]) and same_pin(prior5["complete_records"],prior5_ret["complete_records"])
 assert prior5["cache_objects_before"]==prior5_ret["prior_objects"]==121 and prior5["cache_packs_before"]==prior5_ret["prior_packs"]==63
 assert prior5["cache_objects_after"]==prior5_ret["new_cache_objects"]==122 and prior5["cache_packs_after"]==prior5_ret["new_cache_packs"]==64
 assert prior5_ret["all_prior_objects_preserved_without_rebuild"] is True and prior5_ret["new_object_container_full_readback"] is True
 assert prior5_ret["new_object_decompressions_by_root"]==prior5_ret["new_object_compiler_replays"]==0
 assert prior5_ret["original_consumed_once"] is True and prior5_ret["original_must_not_be_requested_again"] is True
 assert same_pin(prior5_ret["prior_cache_index"],identity(prior5_index_raw)) and same_pin(prior5_input["controls"]["cache_pack_index.json"],identity(prior5_index_raw))
 seam=p["paired_seam_module"];accepted5=p["later_six_ci02_cached_module"];failed5_module=p["fresh_modules"][1]
 assert seam=="P196.N228ClosingPrefix85.Phase75PairedResidualSeam" and p["fresh_modules"][0]==seam
 assert p["sources"][seam]["imports"]==["P196.N76LiteralBridge.Adapter"] and "P196.N76LiteralBridge.Adapter" in p["cached_objects"]
 assert prior5_input["order"]==[m for m in p["order"] if m!=seam]
 assert prior5_input["fresh_modules"]==p["historical_later_port_return_ci02_fresh_modules"]
 assert p["fresh_modules"]==[seam]+prior5_input["fresh_modules"][1:]
 assert prior5_input["cache_count"]==121 and prior5_input["cache_pack_count"]==63
 assert prior5_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:121]}
 for m in p["order"][:121]:assert prior5_input["sources"][m]==p["sources"][m]
 for m in prior5_input["fresh_modules"]:assert prior5_input["sources"][m]==p["historical_later_port_return_ci02_source_rows"][m]
 assert accepted5==p["order"][121]==prior5_input["fresh_modules"][0] and failed5_module==prior5_input["fresh_modules"][1]
 assert accepted5 in p["cached_objects"] and accepted5 not in p["fresh_modules"] and p["sources"][accepted5]["kind"]=="checked_later_port_return_ci02_dependency"
 assert p["order"][122]==seam and failed5_module==p["order"][123]
 for m in prior5_input["fresh_modules"][2:]:assert prior5_input["sources"][m]==p["sources"][m]
 assert prior5["successful_sources"]==prior5_ret["successful_sources"]==[{"module":accepted5,"source":p["sources"][accepted5]["pin"]}]
 assert prior5["successful_results"]==prior5_ret["successful_results"] and len(prior5["successful_results"])==1
 known5=prior5["successful_results"][0]
 assert known5==prior5_actual["successful"] and known5["module"]==accepted5 and known5["returncode"]==0 and known5["wall_timeout"] is False and known5["error"] is None
 assert same_pin(known5["source"],p["sources"][accepted5]["pin"]) and same_pin(known5["output"],p["cached_objects"][accepted5])
 assert prior5["successful_audits"]==prior5_ret["successful_audits"] and len(prior5["successful_audits"])==1
 audit5=prior5["successful_audits"][0]
 assert audit5["module"]==accepted5 and audit5["passed"] is True and [x["name"] for x in audit5["audits"]]==prior5_input["module_audits"][accepted5]
 assert len(audit5["audits"])==2 and all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in audit5["audits"])
 assert audit5["expected_markers"]==prior5_input["module_markers"][accepted5] and len(audit5["expected_markers"])==1
 assert prior5["passed_fresh_audits"]==prior5_ret["accepted_fresh_audits"]==2 and prior5["passed_original_Q_endpoints"]==prior5_ret["accepted_original_Q_endpoints"]==1
 assert prior5["new_objects"]==prior5_ret["new_objects"] and len(prior5["new_objects"])==1
 packed5=prior5["new_objects"][0]
 assert packed5["module"]==accepted5 and packed5["part"]==packed5["parts"]==1 and packed5["audit_passed"] is True and packed5["dependency_rebuild"] is False
 assert same_pin(packed5["source"],known5["source"]) and same_pin(packed5["object"],known5["output"]) and same_pin(packed5["record"]["pin"],p["later_six_ci02_object_pack"])
 assert len(packed5["record"]["parts"])==1 and same_pin(packed5["record"]["parts"][0],packed5["record"]["pin"]) and same_pin(packed5["compressed"],p["later_six_ci02_compressed_pin"])
 assert prior5_ret["new_object_containers"]==[packed5["record"]["pin"]]
 failed5=prior5["failed_result"]
 assert failed5==prior5_ret["failed_result"]==prior5_actual["failed"] and failed5["module"]==failed5_module and failed5["returncode"]==1 and failed5["wall_timeout"] is False and failed5["error"] is None and failed5["output"] is None
 assert same_pin(failed5["source"],prior5["failed_source"]) and same_pin(failed5["source"],prior5_input["sources"][failed5_module]["pin"]) and same_pin(failed5["log"],identity(prior5_log_raw))
 assert prior5["failed_audit"]==prior5_ret["failed_audit"] and prior5["failed_audit"]["passed"] is False and any("sorryAx" in x["axioms"] for x in prior5["failed_audit"]["audits"])
 assert prior5["failed_source_accepted"] is False and prior5_ret["failed_source_accepted"] is False and prior5_ret["failed_object"] is None
 assert prior5["unattempted_sources"]==prior5_ret["unattempted_sources"]==[{"module":m,"source":p["sources"][m]["pin"]} for m in p["fresh_modules"][2:]]
 repair5_raw=(bundle/"source_packets/closing_seven_repair01.json").read_bytes();repair5=json.loads(repair5_raw)
 exact(repair5_raw,p["current_closing_seven_repair"])
 assert repair5["module"]==failed5_module and same_pin(repair5["old_source"],failed5["source"]) and same_pin(repair5["source"],p["sources"][failed5_module]["pin"])
 assert same_pin(identity(repair5["source_body"].encode()),p["sources"][failed5_module]["pin"]) and repair5["source_compiled"] is False
 assert p["sources"][failed5_module]["pin"]["git_blob"]!=failed5["source"]["git_blob"] and p["sources"][failed5_module]["imports"]==prior5_input["sources"][failed5_module]["imports"]
 # The latest CI03 attempt failed only the old seam; all122 cached objects remain accepted.
 hist6=bundle/"history/later_port_return_ci03"
 prior6_input_raw=(hist6/"ci_input.json").read_bytes();prior6_input=json.loads(prior6_input_raw)
 prior6_index_raw=(hist6/"cache_pack_index.json").read_bytes();prior6_index=json.loads(prior6_index_raw)
 prior6_out_raw=(hist6/"actual_outcome.json").read_bytes();prior6=json.loads(prior6_out_raw)
 prior6_ret_raw=(hist6/"actual_retention.json").read_bytes();prior6_ret=json.loads(prior6_ret_raw)
 prior6_actual_raw=(hist6/"actual_binding.json").read_bytes();prior6_actual=json.loads(prior6_actual_raw)
 prior6_peer_raw=(hist6/"runtime_peer.json").read_bytes();prior6_peer=json.loads(prior6_peer_raw)
 authority6=p["previous_SeamCI03_authority"]
 for key,data in (("input",prior6_input_raw),("cache_index",prior6_index_raw),("outcome",prior6_out_raw),("retention",prior6_ret_raw),("actual",prior6_actual_raw),("runtime_peer",prior6_peer_raw)):
  exact(data,authority6[key])
 assert prior6["status"]=="REJECTED_PAIRED_SEAM_NO_NEW_OBJECTS" and prior6_ret["status"]=="RETAIN_122_OBJECTS_64_PACKS_NO_REPLAY"
 assert prior6_actual["status"]=="PASS_EXACT_FAILED_ACTUAL_RUN" and prior6_actual["checks_passed"]==279 and prior6_actual["checks_failed"]==[]
 assert prior6_peer["status"].startswith("PASS") and prior6_peer["checks_passed"]==3337 and prior6_peer["checks_failed"]==[]
 assert prior6["candidate"]==prior6_ret["candidate"]==prior6_actual["candidate"]==p["proposed_base"]["commit"]=="40cb8a322eada2f849ab853e8c0e05052d0b6eba"
 assert prior6["tree"]==prior6_ret["tree"]==p["proposed_base"]["tree"]=="f8e70b5644db58925faf7d0efc479f251651f2b0"
 assert prior6["run_id"]==prior6_ret["run_id"]==prior6_actual["run_id"]==52173100057
 assert prior6["job_id"]==prior6_ret["job_id"]==prior6_actual["job_id"]==161332601383
 assert same_pin(prior6["input"],identity(prior6_input_raw)) and same_pin(prior6_ret["input"],identity(prior6_input_raw))
 assert same_pin(prior6_peer["input"],identity(prior6_input_raw)) and same_pin(prior6["runtime_peer"],identity(prior6_peer_raw))
 assert same_pin(prior6_ret["outcome"],identity(prior6_out_raw)) and same_pin(prior6["actual_binding"],identity(prior6_actual_raw))
 assert same_pin(prior6_ret["actual_binding"],identity(prior6_actual_raw)) and same_pin(prior6_ret["prior_cache_index"],identity(prior6_index_raw))
 assert prior6["compiler_invocations"]==prior6_ret["compiler_invocations"]==1
 assert prior6["dependency_rebuilds"]==prior6["known_success_reconstructions"]==prior6["retries"]==0
 assert prior6["successful_sources"]==prior6["successful_results"]==prior6["successful_audits"]==prior6["new_objects"]==[]
 assert prior6_ret["new_object_containers"]==prior6_ret["new_objects"]==[] and prior6_ret["failed_object"] is None
 assert prior6_ret["all_prior_objects_preserved_without_rebuild"] is True
 assert prior6["cache_objects_before"]==prior6["cache_objects_after"]==prior6_ret["new_cache_objects"]==prior6_actual["total_checked_objects"]==122
 assert prior6["cache_packs_before"]==prior6["cache_packs_after"]==prior6_ret["new_cache_packs"]==prior6_actual["total_packs"]==64
 failed6=prior6["failed_result"];seam=p["paired_seam_module"]
 assert failed6==prior6_ret["failed_result"]==prior6_actual["failed"] and failed6["module"]==seam
 assert failed6["returncode"]==1 and failed6["wall_timeout"] is False and failed6["error"] is None and failed6["output"] is None
 assert prior6["failed_source_accepted"] is False and prior6_ret["failed_source_accepted"] is False
 assert prior6["failed_audit"]==prior6_ret["failed_audit"] and prior6["failed_audit"]["passed"] is False
 assert prior6["unattempted_sources"]==prior6_ret["unattempted_sources"]
 assert prior6["unattempted_sources"]==[{"module":m,"source":p["sources"][m]["pin"]} for m in p["fresh_modules"][1:]]
 assert prior6_input["order"]==p["order"] and prior6_input["fresh_modules"]==p["fresh_modules"]
 assert prior6_input["cached_objects"]==p["cached_objects"] and prior6_input["cache_count"]==122
 assert same_pin(prior6_input["controls"]["cache_pack_index.json"],identity(prior6_index_raw))
 assert same_pin(p["controls"]["cache_pack_index.json"],identity(prior6_index_raw))
 for m in p["order"]:
  if m!=seam:assert p["sources"][m]==prior6_input["sources"][m]
 assert same_pin(failed6["source"],prior6_input["sources"][seam]["pin"]) and not same_pin(failed6["source"],p["sources"][seam]["pin"])
 repair6_raw=(bundle/"source_packets/paired_residual_seam_repair01.json").read_bytes();repair6=json.loads(repair6_raw)
 exact(repair6_raw,p["current_seam_source_repair"])
 assert repair6["module"]==seam and same_pin(repair6["old_source"],failed6["source"]) and same_pin(repair6["source"],p["sources"][seam]["pin"])
 assert same_pin(identity(repair6["source_body"].encode()),p["sources"][seam]["pin"]) and repair6["source_compiled"] is False
 assert same_pin(repair6["actual_outcome"],identity(prior6_out_raw)) and same_pin(repair6["actual_retention"],identity(prior6_ret_raw)) and same_pin(repair6["actual_binding"],identity(prior6_actual_raw))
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
 assert index["pack_count"]==64 and index["selected_object_count"]==122
 assert [r["module"] for r in index["objects"]]==p["order"][:122]
 assert len({r["module"] for r in index["objects"]})==122 and len({r["id"] for r in index["packs"]})==64
 assert index["objects"][:120]==prior4_index["objects"] and index["packs"][:62]==prior4_index["packs"]
 assert index["objects"][:121]==prior5_index["objects"] and index["packs"][:63]==prior5_index["packs"]
 assert index["objects"][119]["module"]==following and same_pin(index["objects"][119]["object"],p["cached_objects"][following])
 assert same_pin(index["packs"][61]["pin"],p["following_ci03_object_pack"])
 assert index["objects"][120]["module"]==accepted4 and same_pin(index["objects"][120]["object"],p["cached_objects"][accepted4])
 assert same_pin(index["objects"][120]["source"],known4["source"]) and same_pin(index["objects"][120]["compressed_pin"],packed4["compressed"])
 assert index["objects"][120]["pack_id"]==63 and index["objects"][120]["selector"]==[] and index["objects"][120]["encoding"]=="gzip-mtime0-base64"
 assert same_pin(index["packs"][62]["pin"],p["later_ports_ci01_object_pack"])
 assert index["objects"][-1]["module"]==accepted5 and same_pin(index["objects"][-1]["object"],p["cached_objects"][accepted5])
 assert same_pin(index["objects"][-1]["source"],known5["source"]) and same_pin(index["objects"][-1]["compressed_pin"],packed5["compressed"])
 assert index["objects"][-1]["pack_id"]==64 and index["objects"][-1]["selector"]==[] and index["objects"][-1]["encoding"]=="gzip-mtime0-base64"
 assert same_pin(index["packs"][-1]["pin"],p["later_six_ci02_object_pack"])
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":122,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
