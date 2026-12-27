#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-phase37-backward-five-ci02"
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
 assert p["cache_count"]==110 and len(p["fresh_modules"])==1
 assert len(p["order"])==110+len(p["fresh_modules"]) and len(set(p["order"]))==len(p["order"])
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
 increments=json.loads((bundle/"cache_increment_authority.json").read_bytes())
 assert increments["baseline_objects"]==104 and increments["baseline_packs"]==46
 assert increments["current_objects"]==106 and increments["current_packs"]==48
 assert [x["module"] for x in increments["entries"]]==p["order"][104:106]
 for addition in increments["entries"]:
  saved=json.loads(safe(bundle,addition["outcome_file"]).read_bytes())
  retained=json.loads(safe(bundle,addition["retention_file"]).read_bytes())
  rows=[x for x in saved["results"] if x["module"]==addition["module"]]
  assert len(rows)==1
  known=rows[0];m=addition["module"]
  assert known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][m]["pin"]) and same_pin(known["output"],p["cached_objects"][m])
  packed=resolve(saved if addition["pack_record_origin"]=="outcome" else retained,addition["pack_record_selector"])
  assert packed["module"]==m and packed["audit_passed"] is True and packed["dependency_rebuild"] is False
  assert packed["part"]==1 and packed["parts"]==1
  assert same_pin(packed["source"],p["sources"][m]["pin"]) and same_pin(packed["object"],p["cached_objects"][m])
  assert same_pin(packed["record"]["pin"],addition["pack"]) and same_pin(packed["compressed"],addition["compressed"])
  assert saved["candidate"]==addition["candidate"] and saved["run_id"]==addition["run_id"] and saved["job_id"]==addition["job_id"]
  assert saved["status"]==addition["actual_status"]
 assert increments["entries"][0]["candidate"]==p["prefix89_cache_base"]["commit"]
 failed=json.loads((bundle/"history/third_three_ci01/actual_outcome.json").read_bytes())
 assert failed["candidate"]==p["historical_CI01_base"]["commit"] and failed["tree"]==p["historical_CI01_base"]["tree"]
 assert failed["status"]=="PREFIX88_LEAN1_THREE_PROOF_ERRORS_NO_OBJECT_LATER_TWO_UNATTEMPTED"
 assert failed["compiler_invocations"]==1 and failed["cached_objects_now"]==106 and failed["cache_packs_now"]==48
 assert failed["failed_module"]==p["historical_CI01_fresh_modules"][0] and failed["unattempted_modules"]==p["historical_CI01_fresh_modules"][1:]
 assert failed["new_object_files"]==[]
 partial=json.loads((bundle/"history/third_three_ci02/actual_outcome.json").read_bytes())
 retained=json.loads((bundle/"history/third_three_ci02/actual_retention.json").read_bytes())
 added=json.loads((bundle/"ci02_partial_success_authority.json").read_bytes())
 assert partial["candidate"]==p["historical_CI02_base"]["commit"] and partial["tree"]==p["historical_CI02_base"]["tree"]
 assert partial["status"]=="PREFIX88_AND86_LEAN0_SIX_CLEAN_AUDITS_TWO_Q_TWOVALUES_WRAPPER_FAILED"
 assert partial["compiler_invocations"]==3 and len(partial["results"])==3
 assert partial["new_axiom_audits"]==6 and partial["new_original_Q_endpoints"]==2
 assert partial["cached_objects_now"]==108 and partial["cache_packs_now"]==50
 assert partial["failed_module"]==p["historical_CI02_failed_module"] and partial["results"][2]["returncode"]==1 and partial["results"][2]["output"] is None
 assert same_pin(partial["results"][2]["source"],p["prior_failed_TwoValues_source"])
 assert partial["unattempted_modules"]==[]
 assert retained["candidate"]==partial["candidate"] and retained["run_id"]==partial["run_id"] and retained["job_id"]==partial["job_id"]
 assert len(retained["new_objects"])==2 and len(retained["files"])==2
 assert added["baseline_objects"]==106 and added["current_objects"]==108 and added["current_packs"]==50
 assert [x["module"] for x in added["entries"]]==p["order"][106:108]==partial["successful_modules"]
 for offset,addition in enumerate(added["entries"]):
  known=partial["results"][offset];m=addition["module"];held=retained["new_objects"][offset];packed=retained["files"][offset]
  assert known["module"]==m and known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
  assert same_pin(known["source"],p["sources"][m]["pin"]) and same_pin(known["output"],p["cached_objects"][m])
  assert held["module"]==m and same_pin(held["source"],known["source"]) and same_pin(held["object"],known["output"])
  assert {x["name"] for x in held["audits"]}==set(p["prior_CI02_module_audits"][m]) and len(held["audits"])==3
  assert all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in held["audits"])
  assert packed["module"]==m and packed["selector"]==[] and packed["full_git_blob_exists"] is True and packed["full_body_retained"] is True
  assert same_pin(packed["pin"],addition["pack"]) and same_pin(packed["compressed"],addition["compressed"])
  assert same_pin(addition["source"],known["source"]) and same_pin(addition["object"],known["output"])
 success=json.loads((bundle/"history/third_three_ci03/actual_outcome.json").read_bytes())
 success_retained=json.loads((bundle/"history/third_three_ci03/actual_retention.json").read_bytes())
 success_added=json.loads((bundle/"ci03_success_authority.json").read_bytes())
 assert success["candidate"]==p["two_values_cache_base"]["commit"]
 assert success["tree"]==p["two_values_cache_base"]["tree"]
 assert success["status"]=="REPAIRED_TWOVALUES_LEAN0_TWO_CLEAN_AUDITS_ONE_ORIGINAL_Q_ENDPOINT"
 assert success["compiler_invocations"]==1 and len(success["results"])==1
 assert success["new_axiom_audits"]==2 and success["new_original_Q_endpoints"]==1
 assert success["cached_objects_now"]==109 and success["cache_packs_now"]==51
 assert success["failed_module"] is None and success["unattempted_modules"]==[]
 assert success_retained["candidate"]==success["candidate"] and success_retained["run_id"]==success["run_id"] and success_retained["job_id"]==success["job_id"]
 assert len(success_retained["new_objects"])==1 and len(success_retained["files"])==1
 assert success_added["baseline_objects"]==108 and success_added["current_objects"]==109 and success_added["current_packs"]==51
 assert len(success_added["entries"])==1
 addition=success_added["entries"][0];known=success["results"][0];held=success_retained["new_objects"][0];packed=success_retained["files"][0]
 m=addition["module"]
 assert m==p["order"][108]==p["historical_CI02_failed_module"] and m not in p["fresh_modules"]
 assert known["module"]==m and known["returncode"]==0 and known["wall_timeout"] is False and known["error"] is None
 assert same_pin(known["source"],p["sources"][m]["pin"]) and same_pin(known["output"],p["cached_objects"][m])
 assert held["module"]==m and same_pin(held["source"],known["source"]) and same_pin(held["object"],known["output"])
 assert {x["name"] for x in held["audits"]}==set(p["prior_CI03_module_audits"][m]) and len(held["audits"])==2
 assert all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in held["audits"])
 assert packed["module"]==m and packed["selector"]==[] and packed["full_git_blob_exists"] is True and packed["full_body_retained"] is True
 assert same_pin(packed["pin"],addition["pack"]) and same_pin(packed["compressed"],addition["compressed"])
 assert same_pin(addition["source"],known["source"]) and same_pin(addition["object"],known["output"])
 partial_pair=json.loads((bundle/"history/forward_backward_ci01/actual_outcome.json").read_bytes())
 pair_retained=json.loads((bundle/"history/forward_backward_ci01/actual_retention.json").read_bytes())
 pair_manifest=json.loads((bundle/"history/forward_backward_ci01/actual_manifest.json").read_bytes())
 pair_added=json.loads((bundle/"ci01_partial_success_authority.json").read_bytes())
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
 assert bad["module"]==p["historical_forward_backward_failed_module"]==p["fresh_modules"][0]
 assert bad["returncode"]==1 and bad["wall_timeout"] is False and bad["output"] is None
 assert same_pin(bad["source"],p["prior_failed_BackwardFive_source"]) and not same_pin(bad["source"],p["sources"][bad["module"]]["pin"])
 assert same_pin(pair_retained["failed_source"],bad["source"]) and pair_retained["failed_object_retained"] is False
 assert pair_added["baseline_objects"]==109 and pair_added["baseline_packs"]==51 and pair_added["current_objects"]==110 and pair_added["current_packs"]==52
 assert len(pair_added["entries"])==1
 addition=pair_added["entries"][0];held=pair_retained["new_objects"][0];packed=pair_retained["files"][0]
 m=addition["module"]
 assert m==p["order"][109] and m not in p["fresh_modules"]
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
 isolated=json.loads((bundle/"history/forward_backward_ci02/failure_authority.json").read_bytes())
 stopped=json.loads((bundle/"history/forward_backward_ci02/actual_manifest.json").read_bytes())
 assert isolated["candidate"]==p["historical_forward_backward_ci02_base"]["commit"] and isolated["tree"]==p["historical_forward_backward_ci02_base"]["tree"]
 assert stopped["candidate"]==isolated["candidate"] and str(stopped["run_id"])==str(isolated["run_id"])
 assert stopped["result"]["status"]=="STOPPED_AT_FIRST_FAILURE" and stopped["result"]["compiler_invocations"]==1
 assert stopped["result"]["failed_module"]==p["historical_failed_downstream1066"]
 attempted=[r for r in stopped["result"]["results"] if "returncode" in r]
 assert len(attempted)==1
 bad2=attempted[0]
 assert bad2["module"]==isolated["failed_module"]==p["historical_failed_downstream1066"] and bad2["module"] not in p["order"]
 assert bad2["returncode"]==1 and bad2["wall_timeout"] is False and bad2["error"] is None and bad2["output"] is None
 assert same_pin(bad2["source"],p["prior_failed_downstream1066_source"]) and same_pin(bad2["log"],isolated["failed_log"])
 assert stopped["object_files"]==[] and stopped["raw_output_preservation"]==[]
 previous_input_raw=(bundle/"history/forward_backward_ci02/ci_input.json").read_bytes()
 previous_input=json.loads(previous_input_raw)
 assert same_pin(stopped["input"],identity(previous_input_raw))
 assert previous_input["fresh_modules"]==[bad2["module"],p["leaf"]]
 assert same_pin(previous_input["sources"][p["leaf"]]["pin"],p["prior_failed_isolated_BackwardFive_source"])
 assert p["fresh_modules"]==[isolated["unattempted_module"]]
 assert all(r["module"]!=p["leaf"] for r in stopped["result"]["results"])
 assert same_pin(p["prior_failed_isolated_BackwardFive_source"],isolated["unattempted_source"])
 reused=[r for r in stopped["result"]["results"] if "returncode" not in r]
 assert len(reused)==110 and {r["module"] for r in reused}==set(p["cached_objects"])
 for row in reused:
  assert same_pin(row["source"],p["sources"][row["module"]]["pin"]) and same_pin(row["output"],p["cached_objects"][row["module"]])
 latest_raw=(bundle/"history/backward_five_ci01/actual_outcome.json").read_bytes()
 latest=json.loads(latest_raw)
 latest_retained=json.loads((bundle/"history/backward_five_ci01/actual_retention.json").read_bytes())
 latest_binding=json.loads((bundle/"history/backward_five_ci01/actual_binding.json").read_bytes())
 isolated_input_raw=(bundle/"history/backward_five_ci01/ci_input.json").read_bytes()
 isolated_input=json.loads(isolated_input_raw)
 assert latest["candidate"]==p["proposed_base"]["commit"] and latest["tree"]==p["proposed_base"]["tree"]
 assert latest["status"]=="LEAN1_TWELVE_OPEN_ARITHMETIC_GOALS_NO_ACCEPTED_OBJECT"
 assert latest["run_id"]==52130125861 and latest["job_id"]==161194754776 and latest["run_attempt"]==1
 assert latest["accepted_new_sources"]==0 and latest["accepted_new_audits"]==0 and latest["accepted_original_Q"]==0
 assert latest["cache"]==110 and latest["packs"]==52 and latest["limits"]==p["limits"]
 bad3=latest["failed_result"]
 assert bad3["module"]==p["leaf"] and bad3["returncode"]==1 and bad3["wall_timeout"] is False and bad3["error"] is None and bad3["output"] is None
 assert same_pin(bad3["source"],p["prior_failed_isolated_BackwardFive_source"]) and same_pin(latest["source"],bad3["source"])
 assert not same_pin(bad3["source"],p["sources"][p["leaf"]]["pin"])
 latest_log=(bundle/"history/backward_five_ci01/failed_compiler.log").read_bytes()
 exact(latest_log,bad3["log"]);assert same_pin(latest["compiler_log"],bad3["log"])
 assert latest["failed_declaration"]=="backward_pair" and latest["failed_lines"]==[58] and latest["open_goals"]==12
 assert latest_retained["candidate"]==latest["candidate"] and latest_retained["tree"]==latest["tree"]
 assert latest_retained["run_id"]==latest["run_id"] and latest_retained["job_id"]==latest["job_id"]
 assert latest_retained["accepted_new_objects"]==0 and latest_retained["retained_cache"]==110 and latest_retained["retained_packs"]==52
 assert same_pin(latest_retained["input"],identity(isolated_input_raw))
 assert same_pin(latest_retained["failed_source"],bad3["source"]) and same_pin(latest_retained["compiler_log"],bad3["log"])
 assert latest_binding["status"]=="PASS_EXACT_ACTUAL_FAILURE_BINDING" and latest_binding["checks_passed"]==249 and latest_binding["checks_failed"]==[]
 assert latest_binding["candidate"]==latest["candidate"] and latest_binding["run_id"]==latest["run_id"] and latest_binding["job_id"]==latest["job_id"]
 assert latest_binding["compiler_invocations_observed"]==1 and latest_binding["accepted_new_sources"]==0 and latest_binding["accepted_new_audits"]==0 and latest_binding["accepted_original_Q"]==0
 assert latest_binding["cached_objects_retained"]==110 and latest_binding["packs_retained"]==52 and same_pin(latest_binding["failed_source"],bad3["source"])
 assert isolated_input["order"]==p["order"] and isolated_input["fresh_modules"]==p["fresh_modules"]
 assert isolated_input["cached_objects"]==p["cached_objects"] and isolated_input["selected_modules"]==p["selected_modules"]
 assert isolated_input["cache_count"]==110 and isolated_input["cache_pack_count"]==52
 assert same_pin(isolated_input["sources"][p["leaf"]]["pin"],bad3["source"]) and p["leaf"] not in p["cached_objects"]
 for m in p["order"]:
  if m!=p["leaf"]:assert isolated_input["sources"][m]==p["sources"][m]
 assert p["selected_source_count"]==84 and p["selected_checked_parents"]==83
 assert p["audit_count"]==2 and p["original_Q_endpoint_count"]==1
 assert p["new_mathematical_credit_for_reconstruction"]==0
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==len(p["order"]) and expected["cached_objects"]==110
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
 assert index["pack_count"]==52 and index["selected_object_count"]==110
 assert [r["module"] for r in index["objects"]]==p["order"][:110]
 assert len({r["module"] for r in index["objects"]})==110 and len({r["id"] for r in index["packs"]})==52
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":110,"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
