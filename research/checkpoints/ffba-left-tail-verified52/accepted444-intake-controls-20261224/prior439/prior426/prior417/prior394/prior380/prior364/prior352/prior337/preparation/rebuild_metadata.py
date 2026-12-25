"""Recover exact337 metadata from the saved Accepted9 Library increment; data only."""
from pathlib import Path
import hashlib,json,os,socket,subprocess
HERE=Path(__file__).resolve().parent
REC=HERE/"recovered_increment"
META=REC/"original_artifact"
BASE=META/"published_intake"
OUT=HERE/"frozen"
def forbidden(*a,**k):raise RuntimeError("No process/network/intake/proof in metadata recovery")
for n in ["Popen","run","call","check_call","check_output"]:setattr(subprocess,n,forbidden)
os.system=forbidden
socket.socket=socket.create_connection=forbidden
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def load(p):return json.loads(p.read_bytes())
def verify(p,h):
 b=p.read_bytes();assert sha(b)==h,str(p);return b
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def main():
 assert not OUT.exists(),"Fresh output required"
 pins=load(REC/"preservation_pins.json")
 saved=load(HERE/"library_preservation_receipt.json")
 assert pins["status"]=="TERMINAL_IDENTITY_FROZEN" and saved["status"]=="SAVED_EXACT_ORIGINAL_BYTES"
 assert (pins["run"],pins["job"],pins["artifact_id"])==(51696466392,159807220276,17813351885)
 assert saved["sha256"]=="e432f8cf519c1be34098b28bd9113b4d8646d0a3d3b7ccb9073fa21643aef156"
 prior_files={}
 for n,pin in pins["published_intake_files"].items():
  b=verify(BASE/n,pin["sha256"]);assert len(b)==pin["bytes"]
  prior_files[n]={"bytes":len(b),"sha256":sha(b)}
 assert len(prior_files)==194 and set(prior_files)=={p.relative_to(BASE).as_posix() for p in BASE.rglob("*") if p.is_file()}
 verify(BASE/"intake_reuse328.py","66b958d6858a6743a1d4b74bad1aaecefd167275cebbda03e901cc292550d506")
 core_b=verify(REC/"accepted337_core.json","bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77")
 binding_b=verify(REC/"completion22_original_bindings.json","6dba7203b4e75d532d8fbd6c0667ec94a33b88f20a490962f367f51bddee6866")
 old=load(BASE/"accepted328_core.json");core=json.loads(core_b)
 gate=load(META/"new_target_gate/receipt.json");manifest=load(META/"evidence/target_manifest.json");registry=load(META/"evidence/registry.json")
 targets=manifest["targets"];passed=[(r,g) for r,g in zip(targets,gate["targets"]) if g["status"]=="PASSED"]
 assert len(targets)==25 and sum(len(r["endpoints"]) for r in targets)==57
 assert (len(passed),sum(len(r["endpoints"]) for r,g in passed),len(gate["failed_modules"]),len(gate["blocked_modules"]))==(9,20,5,11)
 assert gate["accepted_object_pairs_unchanged"]==328 and gate["accepted_dependency_compilations_in_this_gate"]==gate["accepted_dependency_replays"]==0
 expected=old["pairs"]+[{k:(g if k=="object_sha256" else r)[k] for k in ["module","source_sha256","object_sha256","imports"]} for r,g in passed]
 assert core["pairs"]==expected and len({r["module"] for r in expected})==337
 assert core["previous_core_sha256"]==sha((BASE/"accepted328_core.json").read_bytes())
 assert core["original_gate_receipt_sha256"]==pins["gate_sha256"]
 history={}
 for p in sorted(META.rglob("*")):
  if not p.is_file():continue
  n=p.relative_to(META).as_posix()
  if n.split("/")[0].startswith("prior_") and not n.endswith(".pyc"):
   b=p.read_bytes();history[n]={"sha256":sha(b),"bytes":len(b)}
 oldconfig=load(BASE/"cohort_binding.json")
 assert all(history.get(n)==pin for n,pin in oldconfig["prior_history_members"].items())
 for n,pin in oldconfig["cohort"]["files"].items():assert history["prior_completion21/"+n]=={k:pin[k] for k in ["sha256","bytes"]}
 assert len(history)==1767
 aliases={
 "accepted328.json":"accepted328.json","plan.json":"plan.json","intake.json":"intake.json",
 "gate_receipt.json":"new_target_gate/receipt.json","prepare_status.json":"prepare_status.json","reuse_prepare_status.json":"reuse_prepare_status.json",
 "target_manifest.json":"evidence/target_manifest.json","registry.json":"evidence/registry.json",
 "source_interface_review.json":"published_controls/source_interface_review.json","source_tree_binding.json":"published_controls/source_tree_binding.json",
 "intake_independent_review.json":"published_controls/intake_independent_review.json",
 "original_controller.py":"published_controls/completion22_runner.py","original_workflow.yml":"published_controls/workflow.yml.txt",
 "original_control_manifest.json":"published_controls/control_manifest.json","original_hosted_validator.py":"published_controls/validate_static.py",
 "original_client_static_validation.json":"published_controls/static_validation.json","original_baseline_controller.py":"published_controls/baseline_completion13_runner.py",
 "original_trusted_build.py":"trusted_build.py","actual_hosted_static_validation.json":"static_review_validation.json","actual_hosted_static_validation.log":"static_review_validation.log"}
 mapped=set(aliases.values())
 for n in pins["published_source_files"]:aliases["source_publication/"+n]="published_sources/"+n
 for n in pins["published_control_files"]:
  m="published_controls/"+n
  if m not in mapped:aliases["control_publication/"+n]=m
 files={n:{"member":m,"sha256":sha((META/m).read_bytes()),"bytes":(META/m).stat().st_size} for n,m in aliases.items()}
 assert len(files)==146
 supplemental={}
 for n,pin in pins["external_peer_review_files"].items():
  b=verify(REC/"activation_peer_review"/n,pin["sha256"]);assert len(b)==pin["bytes"]
  supplemental["supplemental_git_evidence/"+n]=b
 supplemental["supplemental_git_evidence/origin.json"]=verify(REC/"supplemental_activation_evidence.json",pins["external_peer_review_origin_sha256"])
 assert len(supplemental)==20
 cohort={"label":"completion22","new_modules":25,"new_endpoints":57,"registry_key":next(iter(registry)),"passed":[r["module"] for r,g in passed],"passed_endpoints":20,"failed":gate["failed_modules"],"blocked":gate["blocked_modules"],"files":files}
 config={"schema":"p196-exact337-original-cohort-bindings/v1","artifact":{"id":pins["artifact_id"],"bytes":pins["artifact_bytes"],"sha256":pins["artifact_sha256"]},"run":pins["run"],"job":pins["job"],"source_commit":pins["source_commit"],"core328_sha256":sha((BASE/"accepted328_core.json").read_bytes()),"core337_sha256":sha(core_b),"prior328_adapter_sha256":sha((BASE/"intake_reuse328.py").read_bytes()),"prior328_files":prior_files,"prior_history_members":history,"preserved_original_bindings_sha256":sha(binding_b),"cohort":cohort,"supplemental_git_files":{n:{"sha256":sha(b),"bytes":len(b)} for n,b in supplemental.items()},"supplemental_wrapper_review":"supplemental_git_evidence/review.json","supplemental_origin":"supplemental_git_evidence/origin.json"}
 config_b=enc(config)
 assert sha(config_b)=="b264948ba7139622740b3a2c0a632b53e378214bad06d1b490f527a02c746f09","Rebuilt config differs from observed pre-outage exact hash"
 OUT.mkdir()
 for n,pin in prior_files.items():put(OUT/"prior328"/n,verify(BASE/n,pin["sha256"]))
 for n,b in supplemental.items():put(OUT/n,b)
 for n,b in [("accepted337_core.json",core_b),("completion22_original_bindings.json",binding_b),("cohort_binding.json",config_b)]:put(OUT/n,b)
 put(OUT/"preservation/accepted9_library_reference.json",(HERE/"library_preservation_receipt.json").read_bytes())
 for n in ["root_review.json","root_receipt_checks.json","accepted337_expected_pairs.json","validate_original.py"]:put(OUT/"preservation"/n,(REC/"root_independent_terminal_review"/n).read_bytes())
 put(OUT/"README.md",b"# Exact337 original-artifact intake preparation\n\nOriginal328 pairs plus nine independently accepted Completion22 modules and twenty imported axiom audits. Five failures and eleven blocked targets remain excluded; the whole original job remains failed. Exact original source hashes bind public statements; imported audits print their axioms and are not separate type-equivalence theorems.\n\nOne original artifact contains the coherent source/object closure and all old receipt lineage. The nineteen activation Git records remain explicit supplemental evidence, distinct from original ZIP members. No accepted proof is compiled or replayed by this adapter. Its first full prepare/read_intake remains hosted and pending independent review.\n")
 result={"schema":"p196-accepted337-metadata-recovery/v1","status":"EXACT_PREOUTAGE_CONFIG_AND_CONTEXT_RECOVERED_ADAPTER_PENDING","prior_files":194,"prior_history_files":1767,"cohort_files":146,"source_files":121,"original_control_files":14,"supplemental_git_files":19,"accepted_count":337,"previous_count":328,"individual_passes":9,"individual_endpoint_axiom_audits":20,"failed_count":5,"blocked_count":11,"core_sha256":sha(core_b),"config_sha256":sha(config_b),"bindings_sha256":sha(binding_b),"compiler_calls":0,"checker_calls":0,"queries":0,"prepare_calls":0,"read_intake_calls":0,"accepted_rows_calls":0,"intake_fields_calls":0,"original_artifact_downloads":0,"accepted_objects_written":0}
 put(HERE/"recovered_metadata.json",enc(result));print(json.dumps(result,indent=2))
if __name__=="__main__":main()
