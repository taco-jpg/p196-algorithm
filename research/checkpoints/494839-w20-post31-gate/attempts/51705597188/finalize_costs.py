import hashlib,json,pathlib
r=pathlib.Path("/dev/shm/p196_failed43_51705597188")
a=r/"authenticated"
def read(p):return json.loads(p.read_bytes())
def pin(raw):return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def encoded(x):return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
summary=read(a/"DIAGNOSTIC_SUMMARY.json")
res=read(a/"raw/evidence/w20-resource-monitor.json")
pre=read(a/"raw/evidence/w20-prebuild-verification.json")
bound=read(a/"raw/evidence/w20-downstream-cache-binding.json")
baseline=read(r/"BASELINE_RESOURCES.json")
objects=read(r/"BASELINE_OBJECTS.json")
assert pin((r/"BASELINE_OBJECTS.json").read_bytes())["git_blob"]=="3625bc33d630ea2e0693fa6179fa4c1692304808"
assert hashlib.sha256((r/"BASELINE_RESOURCES.json").read_bytes()).hexdigest()=="fdb766d32ce605d1190f660ab59c13d406cb2713a869dc5d1895c4d81d7e7a45"
costs=res["prior_foundation_object_resources"]
assert costs==pre["prior_foundation_object_resources"]==bound["prior_object_resources"]
assert set(costs)==set(baseline) and len(costs)==143
for module,old in baseline.items():
 current=costs[module]
 assert current["original_cost_record"]==old
 for key in ("actual_object_key","known_same_object_compile_replay_seconds","earlier_historical_cost_unknown"):
  assert current[key]==old[key],(module,key)
 for key in ("olean_sha256","trace_sha256","source_sha256"):
  assert current[key]==objects[module][key],(module,key)
 assert current["source_commit"]=="186a3e7aa576fc345706d59a7d2f8dc7be610c2b"
 assert current["run_id"]==51699871899
 assert current["zero_lifetime_cost_inferred"] is False
assert summary["foundation_three_output_changes"]==summary["foundation_all_output_changes"]=={}
assert summary["actual_ledger_unchanged"] is True and summary["actual_ledger_entries"]==6591
assert summary["selected_keys_present_in_actual_ledger"]==[]
assert summary["objects_present"]==143 and summary["new_objects_present"]==[]
assert pre["canonical_started"] is False and res["canonical_was_started"] is False
assert pre["canonical_returncode"] is None and res["actual_canonical_returncode"] is None
assert len(res["invocations"])==4 and all(x["kind"]=="compile" for x in res["invocations"])
assert not set(costs)&{x["module"] for x in res["invocations"]}
partial=read(a/"ZIP_MEMBERS_partial.json");evidence=read(a/"ZIP_MEMBERS_evidence.json")
matches={}
for name,p in evidence.items():
 for candidate in (name,"evidence/"+name):
  if candidate in partial:
   assert p==partial[candidate]
   matches[name]=candidate;break
(a/"DUPLICATE_EVIDENCE.json").write_bytes(encoded(matches))
files={str(p.relative_to(a)):pin(p.read_bytes()) for p in a.rglob("*") if p.is_file()}
summary.update(actual_native_compiler_invocations=4,actual_native_replays=0,
 accepted_foundation_compiler_invocations=0,all143_original_cost_records_preserved_exactly=True,
 all143_numeric_costs_and_object_identities_unchanged=True,
 resource_receipt_wrapper_identified="Existing foundation31 helper wraps each original cost row in original_cost_record.",
 actual_workflow_success=False,compiler_invoked_during_authentication=False,
 cache_installed=False,ledger_mutated=False,proof_acceptance_inferred=False,
 full_capture_claim_for_interrupted_target=False,
 original_prebuild_receipt_retained_without_status_repair=True,
 initial_audit_script=pin((r/"authenticate.py").read_bytes()),
 initial_audit_execution=pin((r/"INITIAL_AUDIT_EXECUTION.json").read_bytes()),
 cost_finalization_script=pin(pathlib.Path(__file__).read_bytes()),
 files=files)
(r/"AUTHENTICATION.json").write_bytes(encoded(summary))
(r/"LOCAL_FILE_PINS.json").write_bytes(encoded(files))
print(json.dumps({"status":"PASS_ORIGINAL_FAILURE_AUTHENTICATION_NOT_ACCEPTANCE",
 "objects":143,"new_objects":0,"unchanged_ledger_entries":6591,"foundation_output_files":1001,
 "inner_members":summary["inner_member_count"],"actual_compiles":4,"actual_replays":0,
 "canonical_started":False,"original143_costs_preserved":True,
 "authentication_pin":pin((r/"AUTHENTICATION.json").read_bytes())}))

