from pathlib import Path
import base64,hashlib,json,os,re,zlib
BASE=Path("/workspace/scratch/2fda1e9ac317")
OLD=BASE/"recovered_after_checkpoint16/orbit_closing11_failed_evidence"
ACT=BASE/"cap_analysis/postcondition_completions/closing11_attempt01"
DEST=BASE/"recovered_after_checkpoint16/orbit_closing11_completion"
OUT=BASE/"recovered_after_checkpoint16/native_closing11_attempt01"
CTRL=BASE/"recovered_after_checkpoint16/root_closing11/controls"
cache={}
streamed={}
def stream(p):
 p=Path(p)
 with p.open('rb') as f:h=hashlib.file_digest(f,'sha256').hexdigest()
 v=(h,p.stat().st_size);streamed[p]=v;return v
def sha(b):return hashlib.sha256(b).hexdigest()
def snap(p):
 p=Path(p)
 if p not in cache:cache[p]=p.read_bytes()
 return cache[p]
def exact(p,h):
 b=snap(p);assert sha(b)==h,(str(p),sha(b),h);return b
def enc(b):return dict(encoding="zlib-base64",bytes=len(b),sha256=sha(b),body=base64.b64encode(zlib.compress(b,9)).decode())
original_raw=exact(OLD/"CLOSING11_FAILED_THREE_STAGE_CAPTURE.json","110d8040a65e9dfca7048f1cbee81bf7fda2bed7e26e6bf9e4ea7ba5a2ad029a")
original=json.loads(original_raw)
primary_raw=exact(OLD/"CLOSING11_PRIMARY_FAILED_EVIDENCE_BINDING.json","c2b64ec0edd7d7b559f224f7178ef8f2c3372365c39b52262b3cac48c472b54e")
primary=json.loads(primary_raw)
assert original["accepted_pair_additions"]==primary["accepted_pair_additions"]==0
assert original["original_completed_targets"]==primary["original_completed_targets"]==[]
inner={}
for n,r in original["files"].items():
 b=zlib.decompress(base64.b64decode(r["body"],validate=True));assert sha(b)==r["sha256"] and len(b)==r["bytes"]
 inner[n]=b
assert len(inner)==207
plan=json.loads(inner["output/native_plan.json"]);master=json.loads(inner["output/strict-object-verification.json"]);target=json.loads(inner["output/target-0.json"])
assert master["status"]==target["status"]=="failed" and master["completed_targets"]==[]
assert len(plan["modules"])==258 and len(plan["target_order"])==9
name=plan["target_order"][0];binding=plan["targets"][name]
assert name=="P196.NeutralNineCap.EightBulkClosingThreeTail"
for n,b in inner.items():
 if n.startswith("output/"):assert snap(OUT/n[7:])==b,n
 elif n.startswith("controls/"):assert snap(CTRL/n[9:])==b,n
completion_raw=exact(ACT/"completion.json","be8fa09663dfe86e2f1be21d8ee68a3733aa44fcfb94149b1e44ca238e5ac0de")
outcome_raw=exact(ACT/"outcome.json","dc18215c6d64f5a06119bdee5a38963cccb2835bc48a22b89d1efe6d842d2e0f")
invocation_raw=exact(ACT/"invocation.json","6f3621372551f22f3fdc9f67521335126af9fd0187177adfc0ea3d9d3855526b")
execution_raw=exact(ACT/"execution_receipt.json","b06b6e0ef6fbf910709356b38802a5a423168b7253d66df3600bb3dc1a081685")
source=exact(ACT/"data_completion_source.py","9757e82c16ec7b8c299270d40e757e7c7886a25a83611e340de0d7bb9d0c2c6e")
assert source==snap(BASE/"cap_analysis/audits/complete_closing11_postconditions.py")
source_review_raw=exact(OLD/"DATA_COMPLETION_SOURCE_REVIEW.json","f9a355bf006f06549e2a94f4903f6256407507fbb8e39074383ebae666189922")
final_review_raw=exact(BASE/"cap_analysis/reviews/CLOSING11_DATA_COMPLETION_FINAL_BINDING.json","97e3a2cad70e281d4ecd7c63fbc6d98f083af290227187c00adc4e1d2c4a3626")
c=json.loads(completion_raw);o=json.loads(outcome_raw);x=json.loads(execution_raw);iv=json.loads(invocation_raw);sr=json.loads(source_review_raw);fr=json.loads(final_review_raw)
assert c["status"]=="DATA_POSTCONDITION_COMPLETION_PASS" and o["status"]=="PASS"
assert c["original_status_preserved"]==o["original_status_preserved"]=="failed"
assert c["original_completed_targets"]==o["original_completed_targets"]==[]
assert c["acceptance_delta"]==o["separate_accepted_pair_additions"]==1
assert c["accepted_endpoint_count"]==o["accepted_endpoint_additions"]==3
assert c["accepted_input_pairs"]==258 and c["resulting_own_pairs"]==259
assert c["classification"]=="SEPARATE_POSTCONDITION_COMPLETION_USING_ORIGINAL_THREE_STRICT_STAGES"
assert c["master_sha256"]==o["original_master_sha256"]==sha(inner["output/strict-object-verification.json"])
assert c["target_receipt_sha256"]==o["original_target_sha256"]==sha(inner["output/target-0.json"])
assert c["plan_sha256"]==sha(inner["output/native_plan.json"])
assert c["controller_sha256"]==sha(inner["controls/native_gate.py"])
assert o["completion_sha256"]==x["completion_sha256"]==sha(completion_raw)
assert x["outcome_sha256"]==sha(outcome_raw) and x["actual_tool_result"]["exit_code"]==0
assert x["status"]=="OBSERVED_PROCESS_EXIT_ZERO" and x["data_completion_invocations"]==1
assert x["failure_json_absent_on_independent_readback"] is True and not (ACT/"failure.json").exists()
assert o["acceptance_requires_failure_json_absent"] is True and o["acceptance_requires_observed_process_exit_code"]==0
assert c["new_stage_invocations"]==o["proof_replay_audit_query_invocations"]==x["helper_controller_compiler_checker_replay_audit_query_invocations"]==0
assert c["original_files_rewritten"] is False
for flag in ["omitted_postconditions_now_verified","exact_current_object_matches_original_compiled_replayed_audited_object","all_inputs_and_external_pins_rehashed_after_validation","source_unchanged_after_original_stages","object_unchanged_after_original_stages","strict_object_and_original_replayed_object_identical","all_eight_later_targets_remain_blocked"]:
 assert c[flag] is True
assert c["reserve_required_at_start_and_end"]==o["min_free_bytes"]==iv["min_free_bytes"]==64*1024**2
assert min(c["free_bytes_at_start"],c["free_bytes_at_end_of_validation"],o["free_bytes_after_completion_persistence"])>=64*1024**2
assert c["data_completion_controller_sha256"]==o["source_sha256"]==iv["source_sha256"]==x["program_sha256"]==sha(source)==sr["source"]["sha256"]
assert x["independent_source_review"]["sha256"]==sha(source_review_raw)
assert fr["status"]=="INDEPENDENT_FINAL_DATA_COMPLETION_BINDING_PASS"
assert fr["actual_completion"]["sha256"]==sha(completion_raw) and fr["actual_outcome"]["sha256"]==sha(outcome_raw)
assert fr["original_capture"]["sha256"]==sha(original_raw) and fr["original_primary"]["sha256"]==sha(primary_raw)
assert fr["acceptance"]["separate_pair_additions"]==1 and fr["acceptance"]["separate_endpoint_additions"]==3

assert c["target"]["module"]==name and c["target"]["source_sha256"]==binding["source_sha256"] and c["target"]["object_sha256"]==target["object_sha256"]
assert c["target"]["endpoints"]==binding["endpoints"] and c["target"]["axioms"]==target["axioms"]==target["build_axioms"]
assert len(c["stage_checks"])==3
for row,key,stem in zip(c["stage_checks"],["build","replay","endpoint_audit"],["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]):
 assert row["stage"]==key and row["result"]==target[key]
 assert row["receipt_sha256"]==sha(inner["output/"+stem+".json"]) and row["log_sha256"]==sha(inner["output/"+stem+".log"])
 assert target[key]["exit_code"]==0 and target[key]["wall_timeout"] is False
 assert target[key]["cpu_limit_seconds"]==1200 and target[key]["wall_limit_seconds"]==1210
 assert target[key]["address_space_limit_bytes"]==8*1024**3 and target[key]["cpu_affinity"]==[0]
 assert target[key]["LEAN_NUM_THREADS"]=="1"
assert len(c["frozen_controls"])==c["frozen_controls_count"]==186
assert {r["path"] for r in c["frozen_controls"]}=={n[9:] for n in inner if n.startswith("controls/")}
for r in c["frozen_controls"]:
 b=inner["controls/"+r["path"]];assert r["sha256"]==sha(b) and r["bytes"]==len(b)
assert len(c["input_checks"])==516
seen=set()
for r in c["input_checks"]:
 n,k=r["module"],r["kind"]; assert n in plan["modules"] and k in ["source","object"] and (n,k) not in seen;seen.add((n,k))
 p=Path(r["path"]); original_path=Path(r["original_path"]);h,size=stream(p)
 assert p==OUT/"payload"/plan["modules"][n][k]
 assert h==r["sha256"]==plan["modules"][n][k+"_sha256"] and stream(original_path)==(h,size)
 assert r["readonly_same_inode"] is True and os.path.samefile(p,original_path) and p.stat().st_mode&0o222==0 and original_path.stat().st_mode&0o222==0
assert seen=={(n,k) for n in plan["modules"] for k in ["source","object"]}
manifest=json.loads(inner["output/artifact_files.json"])
assert len(c["original_manifest"])==len(manifest)==590 and {r["path"] for r in c["original_manifest"]}==set(manifest)
for r in c["original_manifest"]:
 h,size=stream(OUT/r["path"]);assert h==r["sha256"]==manifest[r["path"]] and size==r["bytes"]
assert len(c["target_checks"])==9
for r,n in zip(c["target_checks"],plan["target_order"]):
 b=plan["targets"][n];assert r["module"]==n and r["source_sha256"]==b["source_sha256"]==sha(snap(OUT/"payload"/b["source"]))
 assert r["object_present"]==((OUT/"payload"/b["object"]).exists())==(n==name)
actual=sorted(p.relative_to(OUT/"payload").as_posix() for p in (OUT/"payload/lib").rglob("*.olean"))
assert actual==sorted(c["exact_object_inventory"]) and len(actual)==259
for r in c["runtime"]:
 assert stream(r["path"])[0]==r["sha256"]==plan[r["kind"]+"_sha256"]
assert len(c["external_frozen_inputs"])==18
for r in c["external_frozen_inputs"]:
 h,size=stream(r["path"]);assert h==r["sha256"] and size==r["bytes"]
assert exact(OUT/"strict-object-verification.json",c["master_sha256"])==inner["output/strict-object-verification.json"]
assert exact(OUT/"target-0.json",c["target_receipt_sha256"])==inner["output/target-0.json"]
verified=dict(module=name,source_sha256=binding["source_sha256"],object_sha256=target["object_sha256"],
 receipt_sha256=sha(completion_raw),original_target_receipt_sha256=c["target_receipt_sha256"],
 postcondition_outcome_sha256=sha(outcome_raw),observed_execution_receipt_sha256=sha(execution_raw),
 verification_kind="ORIGINAL_THREE_STRICT_STAGES_PLUS_SEPARATE_DATA_POSTCONDITION_COMPLETION",
 endpoints=binding["endpoints"],axioms=target["axioms"],classification="new_mathematical_result")
rawfiles={"original/failed_capture.json":original_raw,"original/primary_failed_binding.json":primary_raw,
 "completion/completion.json":completion_raw,"completion/outcome.json":outcome_raw,
 "completion/invocation.json":invocation_raw,"completion/execution_receipt.json":execution_raw,
 "completion/data_completion_source.py":source,"reviews/DATA_COMPLETION_SOURCE_REVIEW.json":source_review_raw,
 "reviews/DATA_COMPLETION_FINAL_BINDING.json":final_review_raw,"tools/package_closing11_completion_attempt02.py":Path(__file__).read_bytes(),
 "tools/packaging_attempt01_source.py":snap(DEST/"package_closing11_completion.py"),
 "tools/packaging_attempt01_observation.json":snap(DEST/"PACKAGING_ATTEMPT01_OBSERVATION.json")}
files={n:enc(b) for n,b in rawfiles.items()}
packet={"schema":"p196.closing11.separate_completed_pair_supplement.v1",
 "status":"SEPARATE_POSTCONDITION_COMPLETION_ACCEPTED_PAIR","ordinary_chain_layer":False,
 "original_gate_status":"failed","original_gate_completed_targets":[],"original_gate_pair_additions":0,
 "accepted_input_pairs":258,"resulting_own_pairs":259,"separate_accepted_pair_additions":1,"separate_accepted_endpoint_additions":3,
 "verified_modules":[verified],"original_failed_capture":{"blob":"f369f33687ac7a7bdbfdc8f4eba251cb779f13a3","sha256":sha(original_raw),"bytes":len(original_raw),"records":207},
 "original_primary":{"blob":"4fef2c0c8652ead50b2ecec2aa437ef37c13384f","sha256":sha(primary_raw),"bytes":len(primary_raw)},
 "independent_completion_binding":{"blob":"43553c728e770d20b74dc367027186e177f9e30a","sha256":sha(final_review_raw),"bytes":len(final_review_raw)},
 "source_plan_sha256":c["plan_sha256"],"controller_sha256":c["controller_sha256"],
 "original_master_sha256":c["master_sha256"],"completion_sha256":sha(completion_raw),"outcome_sha256":sha(outcome_raw),
 "execution_receipt_sha256":sha(execution_raw),"completion_source_sha256":sha(source),"file_count":len(files),"files":files,
 "original_files_rewritten":False,"proof_compiler_checker_replay_audit_query_invocations":0,"p196_status":"UNRESOLVED"}
raw=(json.dumps(packet,indent=2)+"\n").encode()
DEST.mkdir(parents=True,exist_ok=True);packet_path=DEST/"closing11_completed_supplement.json";review_path=DEST/"CLOSING11_COMPLETION_PRIMARY_BINDING.json"
assert not packet_path.exists() and not review_path.exists()
report={"schema":"p196.closing11.completion.primary_data_binding.v1","status":"PRIMARY_SEPARATE_COMPLETION_BINDING_PASS",
 "packet":{"path":str(packet_path),"sha256":sha(raw),"bytes":len(raw),"records":len(files),"nested_original_records":207},
 "verified_modules":[verified],"original_master_status":"failed","original_completed_targets":[],"original_gate_additions":0,
 "separate_accepted_modules":1,"separate_accepted_endpoints":3,"separate_accepted_pairs":1,"accepted_input_pairs":258,"resulting_own_pairs":259,
 "original_capture":packet["original_failed_capture"],"original_primary":packet["original_primary"],"independent_completion_binding":packet["independent_completion_binding"],
 "completion_outcome_execution_source_and_review_exact":True,"observed_data_completion_exit_code":0,"failure_json_absent":True,
 "original_three_stage_records_and_axioms_match":True,"postcondition_checks":{"frozen_controls":186,"input_files":516,"readonly_same_inode_input_files":516,"targets":9,"objects":259,"manifest_files":590,"external_frozen_pins":18},
 "original_receipts_unchanged":True,"original_failed_capture_retains_zero_acceptance":True,"historical_reserve":{"start":c["free_bytes_at_start"],"end":c["free_bytes_at_end_of_validation"],"after_persistence":o["free_bytes_after_completion_persistence"],"required":o["min_free_bytes"]},
 "file_hashes":[dict(path=n,bytes=len(b),sha256=sha(b)) for n,b in rawfiles.items()],
 "execution":{"data_only":True,"compiler":0,"checker":0,"replay":0,"imported_audit":0,"project_helper":0,"controller":0,"query":0,"completion_rerun":0},
 "p196_status":"UNRESOLVED"}
report_raw=(json.dumps(report,indent=2)+"\n").encode()
for p,b in cache.items():assert p.read_bytes()==b,str(p)
for p,(h,size) in list(streamed.items()):assert stream(p)==(h,size),str(p)
assert not (ACT/"failure.json").exists()
for p,b in [(packet_path,raw),(review_path,report_raw)]:
 with p.open("xb") as f:f.write(b)
 assert p.read_bytes()==b
print(json.dumps({"packet":{"path":str(packet_path),"sha256":sha(raw),"bytes":len(raw)},"primary":{"path":str(review_path),"sha256":sha(report_raw),"bytes":len(report_raw)},"records":len(files),"nested_original_records":207,"accepted_pair_additions":1,"accepted_endpoint_additions":3,"original_completed_targets":[],"new_proof_invocations":0}))
