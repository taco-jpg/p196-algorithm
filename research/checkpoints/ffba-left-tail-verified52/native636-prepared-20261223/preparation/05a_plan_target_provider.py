from pathlib import Path
import hashlib,json,copy
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");B=R/"native635_reconstructed/sealed_author";O=R/"native636";P=O/"provider";C=O/"controls"
def load(p):return json.loads(Path(p).read_bytes())
def pp(p):
 b=Path(p).read_bytes();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def put(rel,d):
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True);b=(json.dumps(d,indent=2)+"\n").encode()
 if p.exists():assert p.read_bytes()==b,rel
 else:p.write_bytes(b)
 return pp(p)
old=load(B/"controls/target_plan.json");spec=load(P/"copy635_spec.json");acc=load(P/"original635_acceptance.json")
target=copy.deepcopy(old["targets"][4]);s=pp(C/target["source_file"])
target.update(source_sha256=s["sha256"],source_git_blob=s["git_blob"],source_bytes=s["bytes"])
prior=copy.deepcopy(target["source_review"]);prior["path"]="adopted_peers/target_01_prior_cap366.json"
target["source_review"]={"status":"COMPLETE_INDEPENDENT_THREE_FRAGMENT_REPAIR_REVIEW_ATTACHED","path":"adopted_peers/target_01_repair_tail53.json",**pp(C/"adopted_peers/target_01_repair_tail53.json"),"checks":53,"changed_bodies":1,"changed_fragments":3,"complete_report_read":True,"new_gate_native_status":"PENDING_FIRST_EXECUTION_OF_REPAIRED_4BA50","prior_full_source_review":prior,"author_packet":{"preparation_path":"source_repair/COMPLETE_AUTHOR_MAP.json",**pp(O/"preparation/source_repair/COMPLETE_AUTHOR_MAP.json")},"prior_failed_source":{"sha256":old["targets"][4]["source_sha256"],"bytes":12517,"original_run":acc["run"],"original_job":acc["job"],"position":5,"accepted":False,"checker":"UNSTARTED","observed_failure":"LEAN_MAX_HEARTBEATS_WHNF_4000000","original_log":"PERMANENTLY_CLOSED_NO_REACQUISITION"}}
receipt={"schema":"p196-original635-selected317-byte-copy-receipt/v1","status":"PASS_BYTE_COPY_ORIGINAL635_SELECTED317_AND_RUNTIME_ONLY","provider_authority_count":652,"artifact_id":17947780056,"artifact_run_id":52037595427,"artifact_head":acc["original_candidate"],"expected_zip_sha256":spec["artifact"]["sha256"],"actual_zip_sha256":spec["artifact"]["sha256"],"expected_zip_bytes":1026860409,"core652_sha256":pp(C/"core652.json")["sha256"],"copy_spec_sha256":pp(P/"copy635_spec.json")["sha256"],"historical_downloader_sha256":pp(P/"historical_inventory_downloader.py")["sha256"],"download_attempts":1,"download_status":"DOWNLOADED_EXACT_ZIP","copied_pairs":317,"copied_source_files":317,"copied_object_files":317,"copied_runtime_archives":1,"selected_pair_bytes":230679447,"selected_bytes":791096025,"opened_archive_member_bodies":635,"archive_prefix_previously_observed":False,"new_acceptance_claim":False,"original635_gate_or_intake_reexecuted":False,"ready_for_new_proof_gate":False,"prior_authority_reused_without_reassessment":True}
peer={"status":"INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION","prior_full_native635_cap_peer":{"path":"adopted_peers/native635_cap_full_review.json",**pp(C/"adopted_peers/native635_cap_full_review.json"),"checks":3701,"full_code_path_findings":24,"executed_baseline":True,"complete_report_read":True},"actual_executed635_root_gate":{"path":"adopted_peers/native635_root_actual_gate.json",**pp(C/"adopted_peers/native635_root_actual_gate.json")},"prior_source_preserved":True,"current_subject_review_recorded_outside_executable_plan":True}
code=pp(P/"copy_original635_selected317.py")
provider={"id":"original635","packet_directory":"original635-selected317-byte-provider-20261223","commit":None,"script":"copy_original635_selected317.py","script_sha256":code["sha256"],"receipt_file":"copy635_receipt.json","members_file":"selected317_members.json","members_sha256_field":"selected317_manifest_sha256","pairs":317,"bytes":230679447,"runtime_archive":spec["auxiliary_runtime_archive"],"receipt_expected":receipt,"zero_counters":old["providers"][0]["zero_counters"],"input_manifest_file":"provider_inputs/original635.json","input_manifest_sha256":pp(C/"provider_inputs/original635.json")["sha256"],"peer":peer,"source_identity":{**code,"publication":"INACTIVE_SOURCE_PACKET_ROOT_ACTIVATION_PENDING"}}
put("preparation/plan_parts/target.json",target);put("preparation/plan_parts/provider.json",provider)
print(json.dumps({"target":s,"provider":code,"subjects_executed":False}))
