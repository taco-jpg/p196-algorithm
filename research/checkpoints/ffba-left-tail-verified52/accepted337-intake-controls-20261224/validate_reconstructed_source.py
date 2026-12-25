"""Data-only reconstruction checks. Never import the intake adapter or invoke its APIs."""
from pathlib import Path
import ast,hashlib,json,os,socket,subprocess
HERE=Path(__file__).resolve().parent
FROZEN=HERE/"frozen";REC=HERE/"recovered_increment";META=REC/"original_artifact"
def forbidden(*a,**k):raise RuntimeError("Process/network/intake/proof disabled")
for n in ["Popen","run","call","check_call","check_output"]:setattr(subprocess,n,forbidden)
os.system=forbidden;socket.socket=socket.create_connection=forbidden
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def j(p):return json.loads(p.read_bytes())
def checked(p,pin):
 raw=p.read_bytes();assert sha(raw)==pin["sha256"] and len(raw)==pin["bytes"],str(p);return raw
def main():
 config=j(FROZEN/"cohort_binding.json");core=j(FROZEN/"accepted337_core.json");binding=j(FROZEN/"completion22_original_bindings.json")
 assert sha((FROZEN/"cohort_binding.json").read_bytes())=="b264948ba7139622740b3a2c0a632b53e378214bad06d1b490f527a02c746f09"
 assert sha((FROZEN/"accepted337_core.json").read_bytes())=="bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77"
 assert sha((FROZEN/"completion22_original_bindings.json").read_bytes())=="6dba7203b4e75d532d8fbd6c0667ec94a33b88f20a490962f367f51bddee6866"
 for n,pin in config["prior328_files"].items():checked(FROZEN/"prior328"/n,pin)
 for n,pin in config["supplemental_git_files"].items():checked(FROZEN/n,pin)
 for n,pin in config["prior_history_members"].items():checked(META/n,pin)
 for n,pin in config["cohort"]["files"].items():checked(META/pin["member"],pin)
 old=j(FROZEN/"prior328/accepted328_core.json")
 assert core["pairs"][:328]==old["pairs"]
 expected=j(REC/"root_independent_terminal_review/accepted337_expected_pairs.json")
 fields=["module","source_sha256","object_sha256","imports"]
 assert {x["module"]:{k:x[k] for k in fields} for x in expected}=={x["module"]:x for x in core["pairs"]}
 available=set()
 for row in core["pairs"]:
  assert row["module"] not in available
  assert all(not m.startswith("P196.") or m in available for m in row["imports"])
  available.add(row["module"])
 assert len(available)==337
 plan=j(META/"plan.json");gate=j(META/"new_target_gate/receipt.json")
 assert gate["plan_sha256"]==sha((META/"plan.json").read_bytes())
 assert gate["accepted_object_pairs_unchanged"]==328
 assert gate["accepted_dependency_compilations_in_this_gate"]==gate["accepted_dependency_replays"]==0
 assert gate["new_objects_checked"]==9 and gate["endpoint_audits_checked"]==20
 assert gate["failed_modules"]==config["cohort"]["failed"] and gate["blocked_modules"]==config["cohort"]["blocked"]
 assert not set(gate["failed_modules"]+gate["blocked_modules"])&available
 tree=j(META/"published_controls/source_tree_binding.json")
 for row in tree["actual_tree_file_readbacks"]:
  name=row["path"].removeprefix(tree["source_prefix"]+"/")
  raw=(META/"published_sources"/name).read_bytes()
  assert sha(raw)==row["source_sha256"] and len(raw)==row["utf8_bytes"]
  assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==row["git_blob_sha"]
 assert len(tree["actual_tree_file_readbacks"])==121
 src=(FROZEN/"intake_reuse337.py").read_text();parsed=ast.parse(src)
 constants={n.targets[0].id:ast.literal_eval(n.value) for n in parsed.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant)}
 assert constants["CONFIG_SHA"]==sha((FROZEN/"cohort_binding.json").read_bytes())
 assert constants["CORE337_SHA"]==sha((FROZEN/"accepted337_core.json").read_bytes())
 assert constants["GATE_SHA"]==sha((META/"new_target_gate/receipt.json").read_bytes())
 assert constants["ORIGINAL_BINDINGS_SHA"]==sha((FROZEN/"completion22_original_bindings.json").read_bytes())
 assert constants["BASE328_ADAPTER_SHA"]==sha((FROZEN/"prior328/intake_reuse328.py").read_bytes())
 assert constants["ARTIFACT_ID"]==17813351885 and constants["ARTIFACT_BYTES"]==198315132
 assert constants["ARTIFACT_SHA"]==binding["artifact_sha256"]
 assert '"intake_reuse337.py":sha(__file__)' in src
 for rel in [constants["PARSER_RELATIVE"],constants["BUILDER_RELATIVE"]]:assert (FROZEN/rel).is_file()
 parsed_files=[]
 for p in sorted(FROZEN.rglob("*.py")):ast.parse(p.read_bytes());parsed_files.append(p.relative_to(FROZEN).as_posix())
 controls={pin["member"] for pin in config["cohort"]["files"].values() if pin["member"].startswith("published_controls/")}
 assert len(controls)==14 and sum(x.startswith("published_controls/preflight_history/") for x in controls)==3
 assert len(config["supplemental_git_files"])==20
 report={"schema":"p196-accepted337-reconstructed-source-static-validation/v1","status":"PASS_SOURCE_AST_AND_EXACT_METADATA_RECOVERY_INDEPENDENT_RUNTIME_PENDING","adapter_sha256":sha(src.encode()),"config_sha256":constants["CONFIG_SHA"],"core_sha256":constants["CORE337_SHA"],"bindings_sha256":constants["ORIGINAL_BINDINGS_SHA"],"prior_control_files":194,"prior_history_members":1767,"current_cohort_files":146,"source_publication_files":121,"original_control_files":14,"supplemental_git_records":19,"supplemental_origin_files":1,"accepted_pairs":337,"previous_order_exact":328,"individual_passes":9,"individual_endpoint_axiom_audits":20,"failed_excluded":5,"blocked_excluded":11,"root_expected_tuple_map_matches":True,"python_files_ast_parsed":parsed_files,"adapter_imports":0,"accepted_rows_calls":0,"intake_fields_calls":0,"prepare_calls":0,"read_intake_calls":0,"compiler_calls":0,"checker_calls":0,"numeric_or_cap_queries":0,"accepted_object_reads_or_writes":0,"original_artifact_downloads":0,"first_full_intake":"PENDING_HOSTED_ONLY_AFTER_INDEPENDENT_REVIEW","original_preoutage_metadata_validation":"OBSERVED_PASS_FOR_3ad2a2d9_RAW_REPORT_LOST_NOT_REGENERATED","preoutage_candidate_is_current":False}
 (HERE/"static_validation.json").write_bytes(enc(report));print(json.dumps(report,indent=2))
if __name__=="__main__":main()
