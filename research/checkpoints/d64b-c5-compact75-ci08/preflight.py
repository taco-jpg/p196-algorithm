#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-c5-compact75-ci08"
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
 assert p["cache_count"]==113 and len(p["fresh_modules"])==1
 assert len(p["order"])==113+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
 assert len(p["cached_objects"])==113 and set(p["cached_objects"])==set(p["order"][:113])
 assert p["order"][-len(p["fresh_modules"]):]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":len(p["fresh_modules"]),"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 prior5=json.loads((bundle/"ci05_outcome.json").read_bytes())
 assert prior5["status"]=="SIX_NEW_SOURCES_LEAN0_TWELVE_CLEAN_AUDITS_SIX_ORIGINAL_Q_ENDPOINTS"
 assert prior5["candidate"]==p["prior_successful_base"]["commit"]
 assert prior5["compiler_invocations"]==6 and len(prior5["results"])==6
 assert prior5["dependency_rebuilds"]==0 and prior5["new_axiom_audits"]==12 and prior5["new_original_Q_endpoints"]==6
 assert prior5["cached_objects_now"]==104 and prior5["cache_packs_now"]==46
 for offset,known in enumerate(prior5["results"]):
  assert known["module"]==p["order"][98+offset]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][known["module"]]["pin"])
  assert same_pin(known["output"],p["cached_objects"][known["module"]])
 prior=json.loads((bundle/"ci06_outcome.json").read_bytes())
 retained=json.loads((bundle/"ci06_retention.json").read_bytes())
 manifest_raw=(bundle/"ci06_manifest.json").read_bytes();manifest=json.loads(manifest_raw)
 assert prior["status"]=="THREE_NEW_SOURCES_LEAN0_SIX_CLEAN_AUDITS_THREE_ORIGINAL_Q_PHASE75_WALL_TIMEOUT"
 assert prior["candidate"]==p["prior_partial_ci06_base"]["commit"] and prior["tree"]==p["prior_partial_ci06_base"]["tree"]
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
 assert prior["successful_modules"]==p["prior_ci06_successful_modules"]==p["order"][104:107]
 for known in prior["results"][:3]:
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
 # The 108 completed CI06 rows include one failed attempt; only its 107 successful objects are reused.
 # Validate the one new successful Local75 object from the separate failed Compact75CI01 run.
 prior_compact=json.loads((bundle/"compact75_ci01_outcome.json").read_bytes())
 compact_retained=json.loads((bundle/"compact75_ci01_retention.json").read_bytes())
 compact_manifest_raw=(bundle/"compact75_ci01_manifest.json").read_bytes();compact_manifest=json.loads(compact_manifest_raw)
 assert prior_compact["status"]=="LOCAL75_LEAN0_ONE_CLEAN_AUDIT_COMPACT0_WALL_TIMEOUT_COMPACT75_UNATTEMPTED"
 assert prior_compact["candidate"]==p["prior_compact75_cache_base"]["commit"] and prior_compact["tree"]==p["prior_compact75_cache_base"]["tree"]
 assert prior_compact["compiler_invocations"]==2 and len(prior_compact["results"])==2
 assert prior_compact["dependency_rebuilds"]==0 and prior_compact["new_axiom_audits"]==1 and prior_compact["new_original_Q_endpoints"]==0
 assert prior_compact["cached_objects_now"]==108 and prior_compact["cache_packs_now"]==55
 assert same_pin(prior_compact["retention"],identity((bundle/"compact75_ci01_retention.json").read_bytes()))
 assert same_pin(prior_compact["manifest"],identity(compact_manifest_raw)) and same_pin(compact_retained["manifest"],identity(compact_manifest_raw))
 assert compact_retained["old_objects_reused"]==107 and compact_retained["old_packs_reused"]==54
 assert compact_retained["cached_objects_now"]==108 and compact_retained["cache_packs_now"]==55
 assert compact_retained["new_packs"]==1 and len(compact_retained["new_objects"])==1 and compact_retained["failed_object_retained"] is False
 assert compact_manifest["result"]["status"]=="STOPPED_AT_FIRST_FAILURE" and compact_manifest["result"]["compiler_invocations"]==2
 compact_rows={r["module"]:r for r in compact_manifest["result"]["results"]}
 assert len(compact_rows)==109
 for module in p["order"][:107]:
  known=compact_rows[module]
  assert known["status"] in ("REUSED_EXACT_ACCEPTED_OBJECT","REUSED_EXACT_CHECKED_OBJECT") and known["source_compiler_invocations"]==0
  assert same_pin(known["source"],p["sources"][module]["pin"]) and same_pin(known["output"],p["cached_objects"][module])
 local=prior_compact["results"][0];module=local["module"]
 assert module==p["prior_compact75_successful_module"]==p["order"][107] and local==compact_rows[module]
 assert local["returncode"]==0 and local["wall_timeout"] is False and local["error"] is None
 assert same_pin(local["source"],p["sources"][module]["pin"]) and same_pin(local["output"],p["cached_objects"][module])
 kept=compact_retained["new_objects"][0]
 assert kept["module"]==module and same_pin(kept["source"],local["source"]) and same_pin(kept["object"],local["output"]) and same_pin(kept["log"],local["log"])
 logs=[v for path,v in compact_manifest["full_compiler_logs"].items() if path.endswith(module+".log")]
 assert len(logs)==1;log=logs[0];exact(log.encode(),local["log"])
 audit_rows=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
 audit_free=re.findall(r"'([^']+)' does not depend on any axioms",log)
 names=[name for name,_ in audit_rows]+audit_free
 assert len(names)==len(p["prior_compact75_audits"]) and set(names)==set(p["prior_compact75_audits"])
 assert "sorryAx" not in log and all(set(v.strip() for v in namestr.split(",") if v.strip())<=set(p["allowed_axioms"]) for _,namestr in audit_rows)
 assert all(marker in log for marker in p["prior_compact75_markers"])
 failure=prior_compact["results"][1]
 assert failure==compact_rows[failure["module"]] and failure["module"]==p["failed_compact0_module"]==p["failed_compact0_module"]
 assert failure["returncode"]==-9 and failure["wall_timeout"] is True and failure["output"] is None and failure["log"]["bytes"]==0
 assert same_pin(failure["source"],p["failed_compact0_source"])
 assert not same_pin(failure["source"],p["sources"][failure["module"]]["pin"])
 assert prior_compact["unattempted_modules"]==[p["historical_compact75_leaf"]]
 assert same_pin(prior_compact["unattempted"][0]["source"],p["sources"][p["historical_compact75_leaf"]]["pin"])
 assert all(module not in p["fresh_modules"] for module in (p["prior_compact75_successful_module"],"P196.N228ClosingPrefix85.Phase43Prefix668Phase0Sources"))
 # 109 prior result rows include one failure; only 108 successful objects are reused.
 # Bind the distinct failed Compact75CI02 source and exact unchanged cache inventory.
 latest_raw=(bundle/"compact75_ci02_outcome.json").read_bytes();latest=json.loads(latest_raw)
 latest_retained_raw=(bundle/"compact75_ci02_retention.json").read_bytes();latest_retained=json.loads(latest_retained_raw)
 latest_binding_raw=(bundle/"compact75_ci02_actual_binding.json").read_bytes();latest_binding=json.loads(latest_binding_raw)
 historical_input_raw=(bundle/"historical_compact75_ci02_input.json").read_bytes();historical_input=json.loads(historical_input_raw)
 assert latest["status"]=="COMPACT0_LEAN1_TWO_SIMPLIFIER_LIMIT_ERRORS_COMPACT75_UNATTEMPTED"
 assert latest["candidate"]==p["prior_compact75_ci02_base"]["commit"] and latest["tree"]==p["prior_compact75_ci02_base"]["tree"]
 assert same_pin(identity(latest_raw),p["previous_compact75_ci02_outcome"])
 assert same_pin(identity(latest_retained_raw),p["compact75_ci02_retention"]) and same_pin(latest["retention"],identity(latest_retained_raw))
 assert same_pin(identity(latest_binding_raw),p["compact75_ci02_actual_binding"]) and same_pin(latest["actual_binding"],identity(latest_binding_raw))
 assert same_pin(latest["input"],identity(historical_input_raw))
 assert same_pin(latest["runtime_packet"],identity((bundle/"historical_compact75_ci02_runtime_packet.json").read_bytes()))
 assert latest_retained["candidate"]==latest["candidate"] and latest_retained["run_id"]==latest["run_id"] and latest_retained["job_id"]==latest["job_id"]
 assert same_pin(latest_retained["manifest"],latest["manifest"]) and same_pin(latest_retained["complete_records"],latest["complete_records"])
 assert latest_binding["status"]=="PASS_EXACT_ACTUAL_FAILURE_BINDING" and latest_binding["checks_passed"]==246 and latest_binding["checks_failed"]==[]
 assert latest["compiler_invocations"]==1 and latest["dependency_rebuilds"]==0 and len(latest["results"])==1
 latest_failed=latest["results"][0]
 assert latest_failed["module"]==p["failed_compact0_module"] and latest_failed["returncode"]==1
 assert latest_failed["wall_timeout"] is False and latest_failed["error"] is None and latest_failed["output"] is None
 assert same_pin(latest_failed["source"],p["latest_failed_compact0_source"])
 assert not same_pin(latest_failed["source"],p["sources"][latest_failed["module"]]["pin"])
 assert latest["cached_objects_now"]==108 and latest["cache_packs_now"]==55
 assert latest_retained["old_objects_reused"]==108 and latest_retained["old_packs_reused"]==55
 assert latest_retained["cached_objects_now"]==108 and latest_retained["cache_packs_now"]==55
 assert latest_retained["new_objects"]==[] and latest_retained["new_packs"]==0 and latest_retained["failed_object_retained"] is False
 assert latest["unattempted_modules"]==[p["historical_compact75_leaf"]] and latest_retained["unattempted"]==latest["unattempted_modules"]
 assert same_pin(historical_input["sources"][p["historical_compact75_leaf"]]["pin"],p["sources"][p["historical_compact75_leaf"]]["pin"])
 assert historical_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:108]} and historical_input["cache_count"]==108 and historical_input["cache_pack_count"]==55
 latest_log=(bundle/"compact75_ci02_failed_log.txt").read_bytes();exact(latest_log,latest_failed["log"])
 errors=[line for line in latest_log.decode().splitlines() if ": error:" in line]
 assert len(errors)==2 and all(any("Phase43Prefix668Phase0Compact.lean:"+str(n)+":4: error: simp failed, maximum number of steps exceeded" in line for line in errors) for n in (895,943))
 assert latest_log.decode().count("sorryAx")==3 and len(latest["failed_axiom_audits"])==3
 # Bind consumed CI03 failure before the distinct structural proof.
 structural_raw=(bundle/"compact75_ci03_outcome.json").read_bytes();structural=json.loads(structural_raw)
 structural_retained_raw=(bundle/"compact75_ci03_retention.json").read_bytes();structural_retained=json.loads(structural_retained_raw)
 structural_input_raw=(bundle/"historical_compact75_ci03_input.json").read_bytes();structural_input=json.loads(structural_input_raw)
 assert structural["status"]=="COMPACT0_SIMP_FAILURE_COMPACT75_UNATTEMPTED"
 assert structural["candidate"]==p["prior_compact75_ci03_base"]["commit"] and structural["tree"]==p["prior_compact75_ci03_base"]["tree"]
 assert same_pin(identity(structural_raw),p["previous_compact75_ci03_outcome"])
 assert same_pin(identity(structural_retained_raw),p["compact75_ci03_retention"]) and same_pin(structural["retention"],identity(structural_retained_raw))
 assert same_pin(structural["input"],identity(structural_input_raw)) and same_pin(structural_retained["input"],identity(structural_input_raw))
 assert same_pin(structural_retained["runtime_packet"],identity((bundle/"historical_compact75_ci03_runtime_packet.json").read_bytes()))
 assert same_pin(structural_retained["runtime_peer"],identity((bundle/"reviews/compact75_ci03_runtime.json").read_bytes()))
 assert structural_retained["candidate"]==structural["candidate"] and structural_retained["run_id"]==structural["run_id"] and structural_retained["job_id"]==structural["job_id"]
 for field in ("manifest","complete_records","compiler_log","actual_binding"):
  assert same_pin(structural_retained[field],structural[field])
 assert structural["actual_checks_passed"]==246 and structural["actual_checks_failed"]==0
 assert structural["module"]==structural_retained["failed_module"]==p["failed_compact0_module"]
 assert structural["returncode"]==structural_retained["returncode"]==1
 assert structural_retained["wall_timeout"] is False and structural_retained["output"] is None
 assert structural["seconds"]==structural_retained["seconds"]==755.4813649519999
 assert same_pin(structural["source"],p["structural_failed_compact0_source"]) and same_pin(structural_retained["source"],structural["source"])
 assert same_pin(structural_input["sources"][p["failed_compact0_module"]]["pin"],structural["source"])
 assert not same_pin(structural["source"],p["sources"][p["failed_compact0_module"]]["pin"])
 assert structural["errors"]==[{"line":895,"column":4,"message":"simp failed, maximum number of steps exceeded"},{"line":943,"column":4,"message":"simp failed, maximum number of steps exceeded"}]
 assert structural["new_objects"]==structural["accepted_new_math"]==structural["source_audits_accepted"]==0
 assert structural_retained["accepted_new_sources"]==structural_retained["accepted_new_audits"]==0
 assert structural_retained["object_files"]==structural_retained["raw_output_preservation"]==[]
 assert structural["cache_objects"]==structural_retained["cache_objects_retained"]==108
 assert structural["cache_packs"]==structural_retained["cache_packs_retained"]==55
 assert structural["unattempted"]==structural_retained["unattempted"]==[p["historical_compact75_leaf"]]
 assert same_pin(structural_input["sources"][p["historical_compact75_leaf"]]["pin"],p["sources"][p["historical_compact75_leaf"]]["pin"])
 assert structural_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:108]} and structural_input["cache_authority"]=={kind:p["cache_authority"][kind] for kind in structural_input["cache_authority"]}
 assert structural_input["cache_count"]==108 and structural_input["cache_pack_count"]==55
 assert structural_input["limits"]==p["limits"]==structural["limits"]
 assert structural_retained["compiler_invocations_by_retention"]==0 and structural_retained["object_decompressions_by_retention"]==0
 # Bind consumed CI04 whole-source timeout before four new compilation boundaries.
 whole_raw=(bundle/"compact75_ci04_outcome.json").read_bytes();whole=json.loads(whole_raw)
 whole_retained_raw=(bundle/"compact75_ci04_retention.json").read_bytes();whole_retained=json.loads(whole_retained_raw)
 whole_input_raw=(bundle/"historical_compact75_ci04_input.json").read_bytes();whole_input=json.loads(whole_input_raw)
 whole_binding_raw=(bundle/"compact75_ci04_actual_binding.json").read_bytes();whole_binding=json.loads(whole_binding_raw)
 assert whole["status"]=="COMPACT0_WALL_TIMEOUT_EMPTY_LOG_NO_NEW_OBJECT_COMPACT75_UNATTEMPTED"
 assert whole["candidate"]==p["prior_compact75_ci04_base"]["commit"] and whole["tree"]==p["prior_compact75_ci04_base"]["tree"]
 assert same_pin(identity(whole_raw),p["previous_compact75_ci04_outcome"])
 assert same_pin(identity(whole_retained_raw),p["compact75_ci04_retention"]) and same_pin(whole["retention"],identity(whole_retained_raw))
 assert same_pin(identity(whole_binding_raw),p["compact75_ci04_actual_binding"]) and same_pin(whole["actual_binding"],identity(whole_binding_raw))
 assert same_pin(whole["input"],identity(whole_input_raw)) and same_pin(whole_retained["input"],identity(whole_input_raw))
 assert same_pin(whole["runtime_packet"],identity((bundle/"historical_compact75_ci04_runtime_packet.json").read_bytes()))
 assert same_pin(whole["runtime_peer"],identity((bundle/"reviews/compact75_ci04_runtime.json").read_bytes()))
 assert whole_retained["candidate"]==whole["candidate"] and whole_retained["run_id"]==whole["run_id"] and whole_retained["job_id"]==whole["job_id"]
 assert same_pin(whole_retained["manifest"],whole["manifest"]) and same_pin(whole_retained["complete_records"],whole["records"])
 assert whole_binding["status"]=="PASS_EXACT_ACTUAL_FAILURE_BINDING" and whole_binding["checks_passed"]==246 and whole_binding["checks_failed"]==[]
 assert whole["accepted_new_sources"]==whole["accepted_new_audits"]==whole["accepted_original_Q"]==0
 failure=whole["failed_result"]
 assert failure==whole_retained["failed_result"] and failure["module"]==p["failed_compact0_module"]
 assert failure["returncode"]==-9 and failure["wall_timeout"] is True and failure["error"] is None and failure["output"] is None
 assert failure["seconds"]==1200.011759882 and failure["log"]["bytes"]==0
 assert whole["failure_localized"] is False and whole["proof_verdict"]=="UNKNOWN"
 assert same_pin(failure["source"],p["consumed_whole_compact0_source"])
 assert same_pin(whole_input["sources"][failure["module"]]["pin"],failure["source"])
 assert not same_pin(p["sources"][failure["module"]]["pin"],failure["source"])
 assert whole["cache"]==whole_retained["old_objects_reused"]==whole_retained["cached_objects_now"]==108
 assert whole["packs"]==whole_retained["old_packs_reused"]==whole_retained["cache_packs_now"]==55
 assert whole_retained["new_objects"]==whole_retained["files"]==[] and whole_retained["new_packs"]==0
 assert whole["unattempted"]==whole_retained["unattempted"]==[p["historical_compact75_leaf"]]
 assert same_pin(whole_input["sources"][p["historical_compact75_leaf"]]["pin"],p["sources"][p["historical_compact75_leaf"]]["pin"])
 assert whole_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:108]} and whole_input["cache_authority"]=={kind:p["cache_authority"][kind] for kind in whole_input["cache_authority"]}
 assert whole_input["limits"]==whole["limits"]==p["limits"]
 assert whole_retained["compiler_invocations_by_retention"]==whole_retained["object_decompressions_by_retention"]==0
 # Bind only the two actual CI05 successes; the reverse timeout grants no cache identity.
 split_raw=(bundle/"compact75_ci05_outcome.json").read_bytes();split=json.loads(split_raw)
 split_retained_raw=(bundle/"compact75_ci05_retention.json").read_bytes();split_retained=json.loads(split_retained_raw)
 split_binding_raw=(bundle/"compact75_ci05_actual_binding.json").read_bytes();split_binding=json.loads(split_binding_raw)
 split_manifest_raw=(bundle/"compact75_ci05_manifest.json").read_bytes();split_manifest=json.loads(split_manifest_raw)
 split_input_raw=(bundle/"historical_compact75_ci05_input.json").read_bytes();split_input=json.loads(split_input_raw)
 assert split["status"]=="TWO_CHECKED_SOURCES_THEN_REVERSE_CONVERSION_TIMEOUT"
 assert split["candidate"]==split_retained["candidate"]==p["prior_compact75_ci05_base"]["commit"]
 assert split["tree"]==split_retained["tree"]==p["prior_compact75_ci05_base"]["tree"]
 assert split["run_id"]==split_retained["run_id"] and split["job_id"]==split_retained["job_id"]
 assert same_pin(identity(split_raw),p["previous_compact75_ci05_outcome"])
 assert same_pin(identity(split_retained_raw),p["compact75_ci05_retention"]) and same_pin(split["retention"],identity(split_retained_raw))
 assert same_pin(identity(split_binding_raw),p["compact75_ci05_actual_binding"]) and same_pin(split["actual_binding"],identity(split_binding_raw))
 assert same_pin(identity(split_manifest_raw),p["compact75_ci05_manifest"]) and same_pin(split["manifest"],identity(split_manifest_raw))
 assert same_pin(split["input"],identity(split_input_raw)) and same_pin(split_retained["input"],identity(split_input_raw))
 assert split_binding["status"]=="PASS_EXACT_ACTUAL_RUN" and split_binding["checks_passed"]==277 and split_binding["checks_failed"]==[]
 assert split["compiler_invocations"]==3 and split["successful_source_files"]==2 and split["accepted_theorem_audits"]==1 and split["accepted_original_Q_endpoints"]==0
 assert split["cache_objects"]==110 and split["cache_packs"]==59
 assert split_retained["cache"]["prior_objects"]==108 and split_retained["cache"]["prior_packs"]==55
 assert split_retained["cache"]["added_objects"]==2 and split_retained["cache"]["added_object_containers"]==4
 assert split_retained["cache"]["retained_objects"]==110 and split_retained["cache"]["retained_packs"]==59
 assert split_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:108]}
 assert split_input["cache_authority"]=={kind:p["cache_authority"][kind] for kind in split_input["cache_authority"]}
 actual_rows=split_manifest["result"]["results"]
 assert split_manifest["result"]["status"]=="STOPPED_AT_FIRST_FAILURE" and split_manifest["result"]["compiler_invocations"]==3
 assert len(actual_rows)==111 and [r["module"] for r in actual_rows[:108]]==p["order"][:108]
 for known in actual_rows[:108]:
  assert known["source_compiler_invocations"]==0
  assert same_pin(known["source"],p["sources"][known["module"]]["pin"]) and same_pin(known["output"],p["cached_objects"][known["module"]])
 assert [r["module"] for r in split["successful_files"]]==p["prior_compact75_ci05_successful_modules"]==p["order"][108:110]
 assert split["successful_files"]==split_retained["successes"]
 for offset,known in enumerate(split["successful_files"]):
  module=known["module"];observed=actual_rows[108+offset]
  assert observed["module"]==module and observed["returncode"]==0 and observed["wall_timeout"] is False and observed["error"] is None
  assert same_pin(observed["source"],known["source"]) and same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(observed["output"],known["object"]) and same_pin(known["object"],p["cached_objects"][module])
  assert same_pin(observed["log"],known["log"]) and known["source_compiler_invocations"]==1
  assert known["audits"]==p["prior_compact75_ci05_audits"][module] and known["markers"]==p["prior_compact75_ci05_markers"][module]
  log_text=split_manifest["full_compiler_logs"]["records/run/"+str(109+offset)+"_"+module+".log"]
  exact(log_text.encode(),known["log"])
  assert "sorryAx" not in log_text and all(marker in log_text for marker in known["markers"])
  for audit in known["audits"]:
   assert audit["axioms"]==[] and "'"+audit["name"]+"' does not depend on any axioms" in log_text
  assert module not in p["fresh_modules"]
 failed=actual_rows[-1]
 assert failed["module"]==p["failed_from_flat_module"]==split["failed_file"]["module"]
 assert failed["returncode"]==-9 and failed["wall_timeout"] is True and failed["error"] is None and failed["output"] is None
 assert failed["seconds"]==split["failed_file"]["seconds"]==1200.0206018589997 and failed["log"]["bytes"]==0
 assert same_pin(failed["source"],p["failed_from_flat_source"]) and same_pin(failed["source"],split_input["sources"][failed["module"]]["pin"])
 assert not same_pin(failed["source"],p["sources"][failed["module"]]["pin"])
 assert split["unattempted"]==p["prior_compact75_ci07_successful_modules"][1:3]
 assert [row["module"] for row in split_retained["unattempted"]]==split["unattempted"]
 for pending in split_retained["unattempted"]:
  assert same_pin(pending["source"],p["sources"][pending["module"]]["pin"])
 assert split["dependency_rebuilds"]==split_retained["dependency_rebuilds"]==0
 # Bind the latest CI06 failure separately from the successful cache authority.
 latest6_raw=(bundle/"compact75_ci06_failure_outcome.json").read_bytes();latest6=json.loads(latest6_raw)
 latest6_ret_raw=(bundle/"compact75_ci06_failure_retention.json").read_bytes();latest6_ret=json.loads(latest6_ret_raw)
 latest6_binding_raw=(bundle/"compact75_ci06_failure_actual_binding.json").read_bytes();latest6_binding=json.loads(latest6_binding_raw)
 latest6_input_raw=(bundle/"historical_compact75_ci06_input.json").read_bytes();latest6_input=json.loads(latest6_input_raw)
 latest6_log=(bundle/"compact75_ci06_failure.log").read_bytes()
 assert same_pin(identity(latest6_raw),p["previous_compact75_ci06_outcome"])
 assert same_pin(identity(latest6_ret_raw),p["compact75_ci06_retention"]) and same_pin(latest6["retention"],identity(latest6_ret_raw))
 assert same_pin(identity(latest6_binding_raw),p["compact75_ci06_actual_binding"]) and same_pin(latest6["actual_binding"],identity(latest6_binding_raw))
 assert same_pin(latest6["input"],identity(latest6_input_raw)) and same_pin(latest6_ret["input"],identity(latest6_input_raw))
 assert latest6["status"]=="LEAN1_REDUNDANT_GENERALIZATION_NO_NEW_OBJECT"
 assert latest6["candidate"]==latest6_ret["candidate"]==p["prior_compact75_ci06_base"]["commit"]
 assert latest6["tree"]==latest6_ret["tree"]==p["prior_compact75_ci06_base"]["tree"]
 assert latest6["run_id"]==latest6_ret["run_id"]==52140725345 and latest6["job_id"]==latest6_ret["job_id"]==161228806447
 assert latest6_binding["status"]=="PASS_EXACT_ACTUAL_FAILURE" and latest6_binding["checks_passed"]==249 and latest6_binding["checks_failed"]==[]
 assert latest6["compiler_invocations"]==1 and latest6["successful_source_files"]==latest6["accepted_audits"]==latest6["accepted_original_Q_endpoints"]==0
 assert latest6["successes"]==latest6["object_files"]==[] and latest6_ret["no_new_object"] is True
 assert latest6["cache_objects"]==110 and latest6["cache_packs"]==59 and latest6["physical_cache_files"]==61 and latest6["cache_increment"]==0
 assert latest6_ret["cache"]=={"prior_objects":110,"prior_packs":59,"retained_objects":110,"retained_packs":59,"physical_files":61,"added_objects":0}
 assert same_pin(latest6_ret["prior_checked_cache_authority"],p["compact75_ci05_retention"])
 failed6=latest6["failed"]
 assert failed6==latest6_ret["failed"]==latest6_binding["failed_result"] and failed6["module"]==p["prior_compact75_ci07_successful_modules"][0]
 assert failed6["returncode"]==1 and failed6["wall_timeout"] is False and failed6["error"] is None and failed6["output"] is None
 assert same_pin(failed6["source"],p["latest_failed_from_flat_source"]) and same_pin(failed6["source"],latest6_input["sources"][failed6["module"]]["pin"])
 assert not same_pin(failed6["source"],p["sources"][failed6["module"]]["pin"])
 exact(latest6_log,failed6["log"]);assert same_pin(identity(latest6_log),p["compact75_ci06_compiler_log"])
 assert latest6["failure_location"]=={"line":45,"column":2,"message":"unnecessary 'generalizing' argument, variable 'body' is generalized automatically"}
 assert latest6["rejected_audits"]==[{"name":"N228ClosingPrefix85.C5Phase0Compact.flat_to_state","axioms":["sorryAx"]}]
 assert "unnecessary 'generalizing' argument" in latest6_log.decode() and "sorryAx" in latest6_log.decode()
 assert latest6["unattempted"]==latest6_ret["unattempted"] and [r["module"] for r in latest6["unattempted"]]==p["prior_compact75_ci07_successful_modules"][1:3]
 for pending in latest6["unattempted"]:assert same_pin(pending["source"],p["sources"][pending["module"]]["pin"])
 assert latest6_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:110]} and latest6_input["cache_authority"]=={kind:p["cache_authority"][kind] for kind in latest6_input["cache_authority"]}
 assert latest6_input["order"]==p["order"][:-1] and latest6_input["fresh_modules"]==p["prior_compact75_ci07_successful_modules"]
 for module in latest6_input["order"]:
  assert latest6_input["sources"][module]["imports"]==p["sources"][module]["imports"]
  if module!=failed6["module"]:assert same_pin(latest6_input["sources"][module]["pin"],p["sources"][module]["pin"])
 assert p["historical_compact75_leaf"]==p["prior_compact75_ci07_successful_modules"][2]=="P196.N228ClosingPrefix85.Phase43Prefix668Phase75Compact"
 assert p["fresh_modules"]==["P196.N228ClosingPrefix85.Phase0CompactClosure"]
 assert p["sources"][p["leaf"]]["imports"]==["P196.N76LiteralBridge.PeriodicAdapter","P196.N228ClosingPrefix85.Phase43Prefix668Phase0CompactDefs"]
 assert p["endpoint_categories"]=={"entry_endpoints":0,"conditional_closure_endpoints":4,"audit_bookkeeping_total":4,"First228_constructions":0}
 assert p["original_Q_endpoint_count"]==sum(p["module_original_Q_counts"].values())==0
 assert p["conditional_closure_endpoint_count"]==sum(p["module_conditional_closure_counts"].values())==4
 assert p["module_original_Q_counts"]=={p["leaf"]:0}
 assert p["module_conditional_closure_counts"]=={p["leaf"]:4}
 # CI07 supplies three successful cache objects and one distinct failed closure.
 latest7_raw=(bundle/"compact75_ci07_outcome.json").read_bytes();latest7=json.loads(latest7_raw)
 latest7_ret_raw=(bundle/"compact75_ci07_retention.json").read_bytes();latest7_ret=json.loads(latest7_ret_raw)
 latest7_binding_raw=(bundle/"compact75_ci07_actual_binding.json").read_bytes();latest7_binding=json.loads(latest7_binding_raw)
 latest7_manifest_raw=(bundle/"compact75_ci07_manifest.json").read_bytes();latest7_manifest=json.loads(latest7_manifest_raw)
 latest7_input_raw=(bundle/"historical_compact75_ci07_ci_input.json").read_bytes();latest7_input=json.loads(latest7_input_raw)
 assert same_pin(identity(latest7_raw),p["previous_compact75_ci07_outcome"])
 assert same_pin(identity(latest7_ret_raw),p["compact75_ci07_retention"]) and same_pin(latest7["retention"],identity(latest7_ret_raw))
 assert same_pin(identity(latest7_binding_raw),p["compact75_ci07_actual_binding"]) and same_pin(latest7["actual_binding"],identity(latest7_binding_raw))
 assert same_pin(identity(latest7_manifest_raw),p["compact75_ci07_manifest"]) and same_pin(latest7["manifest"],identity(latest7_manifest_raw))
 assert same_pin(latest7["input"],identity(latest7_input_raw)) and same_pin(latest7_ret["input"],identity(latest7_input_raw))
 assert latest7["candidate"]==latest7_ret["candidate"]==p["proposed_base"]["commit"]
 assert latest7["tree"]==latest7_ret["tree"]==p["proposed_base"]["tree"]
 assert latest7["run_id"]==latest7_ret["run_id"]==52144751877 and latest7["job_id"]==latest7_ret["job_id"]==161241634454
 assert latest7["status"]=="THREE_CHECKED_SOURCES_THEN_CLOSURE_ASSOCIATIVITY_FAILURE"
 assert latest7_binding["status"]=="PASS_EXACT_ACTUAL_RUN" and latest7_binding["checks_passed"]==294 and latest7_binding["checks_failed"]==[]
 assert latest7["compiler_invocations"]==4 and latest7["successful_source_files"]==3 and latest7["accepted_theorem_audits"]==9
 assert latest7["accepted_original_Q_endpoints"]==2 and latest7["accepted_conditional_closure_endpoints"]==latest7["First228_constructions"]==0
 assert latest7["cache_objects"]==113 and latest7["cache_packs"]==62 and latest7["physical_cache_files"]==64
 assert latest7_ret["cache"]=={"prior_objects":110,"prior_packs":59,"prior_physical_files":61,"retained_objects":113,"retained_packs":62,"physical_files":64,"added_objects":3}
 assert latest7["successes"]==latest7_ret["successes"]
 assert [r["module"] for r in latest7["successes"]]==p["prior_compact75_ci07_successful_modules"]==p["order"][110:113]
 rows7=latest7_manifest["result"]["results"]
 assert latest7_manifest["result"]["status"]=="STOPPED_AT_FIRST_FAILURE" and latest7_manifest["result"]["compiler_invocations"]==4
 assert len(rows7)==114 and [r["module"] for r in rows7]==p["order"]
 assert latest7_input["order"]==p["order"] and latest7_input["cached_objects"]=={m:p["cached_objects"][m] for m in p["order"][:110]}
 assert latest7_input["cache_authority"]=={kind:p["cache_authority"][kind] for kind in latest7_input["cache_authority"]}
 assert latest7_input["fresh_modules"]==p["prior_compact75_ci07_successful_modules"]+[p["leaf"]]
 for known in rows7[:110]:
  module=known["module"]
  assert known["status"] in ("REUSED_EXACT_ACCEPTED_OBJECT","REUSED_EXACT_CHECKED_OBJECT") and known["source_compiler_invocations"]==0
  assert same_pin(known["source"],p["sources"][module]["pin"]) and same_pin(known["output"],p["cached_objects"][module])
 cache7=json.loads((bundle/"cache_pack_index.json").read_bytes())
 assert len(latest7_manifest["object_files"])==3
 for offset,known in enumerate(latest7["successes"]):
  module=known["module"];observed=rows7[110+offset]
  assert observed["module"]==module and observed["returncode"]==0 and observed["wall_timeout"] is False and observed["error"] is None
  assert same_pin(observed["source"],known["source"]) and same_pin(known["source"],p["sources"][module]["pin"])
  assert same_pin(observed["output"],known["object"]) and same_pin(known["object"],p["cached_objects"][module])
  assert same_pin(observed["log"],known["log"]) and known["source_compiler_invocations"]==1
  assert known["audits"]==p["prior_compact75_ci07_audits"][module] and known["markers"]==p["prior_compact75_ci07_markers"][module]
  log7=latest7_manifest["full_compiler_logs"]["records/run/"+str(111+offset)+"_"+module+".log"]
  exact(log7.encode(),known["log"])
  found7=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log7)
  free7=re.findall(r"'([^']+)' does not depend on any axioms",log7)
  audit7=[{"name":n,"axioms":[a.strip() for a in values.split(",") if a.strip()]} for n,values in found7]+[{"name":n,"axioms":[]} for n in free7]
  assert len(audit7)==len(known["audits"]) and {a["name"] for a in audit7}=={a["name"] for a in known["audits"]}
  assert "sorryAx" not in log7 and all(set(a["axioms"])<=set(p["allowed_axioms"]) for a in audit7)
  assert all(marker in log7 for marker in known["markers"])
  assert module not in p["fresh_modules"] and p["sources"][module]["kind"]=="checked_compact75_ci07_dependency"
  container=known["object_containers"][0];published=latest7_manifest["object_files"][offset];pack=cache7["packs"][59+offset];obj=cache7["objects"][110+offset]
  assert len(known["object_containers"])==1 and container["part"]==container["parts"]==1 and container["whole_container_separately_created"] is True
  assert same_pin(container["pin"],published["record"]["pin"]) and same_pin(container["pin"],pack["pin"])
  assert container["path"]==published["path"]==pack["previous_path"] and pack["id"]==60+offset
  assert same_pin(container["source"],known["source"]) and same_pin(container["object"],known["object"])
  assert same_pin(container["compressed"],published["compressed"]) and same_pin(container["compressed"],obj["compressed_pin"])
  assert obj["module"]==module and obj["pack_id"]==pack["id"] and obj["selector"]==[]
  assert same_pin(obj["source"],known["source"]) and same_pin(obj["object"],known["object"])
 failed7=latest7["failed"]
 assert failed7==latest7_ret["failed"]==rows7[-1] and failed7["module"]==p["leaf"]
 assert failed7["returncode"]==1 and failed7["wall_timeout"] is False and failed7["error"] is None and failed7["output"] is None
 assert same_pin(failed7["source"],p["latest_failed_closure_source"]) and same_pin(failed7["source"],latest7_input["sources"][p["leaf"]]["pin"])
 assert not same_pin(failed7["source"],p["sources"][p["leaf"]]["pin"]) and p["leaf"] not in p["cached_objects"]
 failed7_log=latest7_manifest["full_compiler_logs"]["records/run/114_"+p["leaf"]+".log"]
 exact(failed7_log.encode(),failed7["log"])
 assert "List.append_cancel_left he" in failed7_log and "sorryAx" in failed7_log
 assert latest7["unattempted"]==latest7_ret["unattempted"]==[]
 for module in p["order"]:
  assert latest7_input["sources"][module]["imports"]==p["sources"][module]["imports"]
  if module!=p["leaf"]:assert same_pin(latest7_input["sources"][module]["pin"],p["sources"][module]["pin"])
 assert p["new_mathematical_credit_for_reconstruction"]==0
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==113
 assert expected["order"]==p["order"] and expected["fresh_modules"]==p["fresh_modules"]
 assert expected["limits"]==p["limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"])
 assert expected["total_audits"]==p["audit_count"] and expected["original_Q_targets"]==p["original_Q_endpoint_count"]
 assert expected["conditional_closure_targets"]==p["conditional_closure_endpoint_count"] and expected["endpoint_categories"]==p["endpoint_categories"]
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
 assert p["selected_source_count"]==108 and p["selected_dependency_count"]==107
 assert p["cache_only_modules"]==["P196.N228ClosingPrefix85.C14Phase45Prefix8486Boundary37","P196.N228ClosingPrefix85.Phase75FullPredecessorLocal","P196.N228ClosingPrefix85.Phase43Prefix668Phase0CompactToFlat"]+p["prior_compact75_ci07_successful_modules"]
 assert selected["order"]==p["selected_order"]==[module for module in p["order"] if module not in p["cache_only_modules"]]
 assert len(selected["sources"])==108 and set(selected["sources"])==set(selected["order"])
 assert selected["counts"]=={"sources":108,"accepted_dependencies":73,"locally_checked_dependencies":34,"known_success_dependencies":107,"new_uncompiled":1}
 for module in selected["order"]:
  assert same_pin(selected["sources"][module]["pin"],p["sources"][module]["pin"])
  assert selected["sources"][module]["imports"]==p["sources"][module]["imports"]
 assert all(module in p["cached_objects"] and module not in p["fresh_modules"] for module in p["cache_only_modules"])
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==p["fresh_modules"] and release["new_sources"]=={m:p["sources"][m]["pin"] for m in p["fresh_modules"]}
 assert release["compiler_invocations"]==len(p["fresh_modules"]) and release["retries"]==0 and release["limits"]==p["limits"]
 assert release["endpoint_categories"]==p["endpoint_categories"]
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
 assert index["pack_count"]==62 and index["selected_object_count"]==113 and index["physical_file_count"]==64
 assert [r["module"] for r in index["objects"]]==p["order"][:113]
 assert len({r["module"] for r in index["objects"]})==113 and len({r["id"] for r in index["packs"]})==62
 assert sum(len(r.get("transport_parts",[r])) for r in index["packs"])==64
 pack_data={};pack_observations=[]
 for row in index["packs"]:
  transport=[]
  if "transport_parts" in row:
   assert row["id"] in (57,58) and len(row["transport_parts"])==2
   pieces=[]
   for part in row["transport_parts"]:
    piece=safe(bundle,part["file"]).read_bytes();part_pin=exact(piece,part["pin"])
    assert len(piece)<=1500000
    pieces.append(piece);transport.append({"file":part["file"],"pin":part_pin})
   b=b"".join(pieces)
   assert len(b)==2000782
  else:b=safe(bundle,row["file"]).read_bytes()
  q=exact(b,row["pin"])
  pack_data[row["id"]]=json.loads(b);pack_observations.append({"id":row["id"],"file":row["file"],"pin":q,"transport_parts":transport})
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":113,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
