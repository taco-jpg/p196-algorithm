from pathlib import Path
import json,hashlib,shutil
ROOT=Path("/workspace/scratch/ffba608bf883/ffba_recovery91")
OUT=ROOT/"original614_one_pair_provider";OUT.mkdir(exist_ok=True)
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def jt(x):return json.dumps(x,ensure_ascii=False,indent=2)+"\n"
inputs={
 "core648.json":"ten_ten_window_native_plan/authority/core648.json",
 "original614_acceptance.json":"ten_ten_window_native_plan/custody614/accepted614_intake.json",
 "retained_artifact_metadata.json":"ten_ten_window_native_plan/custody614/retained_artifacts.json",
 "executed614_candidate_binding.json":"ten_ten_window_native_plan/custody614/executed614_candidate_binding.json",
 "executed614_workflow.yml.txt":"ten_ten_window_native_plan/custody614/executed614_workflow.yml.txt",
 "historical_inventory_downloader.py":"native635_reconstructed/sealed_author/provider/historical_inventory_downloader.py"}
pins={}
for rel,origin in inputs.items():
 b=(ROOT/origin).read_bytes();(OUT/rel).write_bytes(b);assert (OUT/rel).read_bytes()==b;pins[rel]=pin(b)
assert pins["core648.json"]["sha256"]=="5a5dfd9503a3fd696da49fca9da1d26f4be78c53485dbb015a9a4225c42707f4"
assert pins["historical_inventory_downloader.py"]["sha256"]=="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
accept=json.loads((OUT/"original614_acceptance.json").read_text());core=json.loads((OUT/"core648.json").read_text());artifact=json.loads((OUT/"retained_artifact_metadata.json").read_text())["artifacts"][0]
pair={"ordinal":614,**core["pairs"][613]};module=pair["module"]
assert module=="P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSevenSmallThirdRaw"
for k in ("module","source_sha256","object_sha256","imports"):assert pair[k]==accept[k]
assert artifact==accept["retained_artifact"]
spec={
"schema":"p196-original614-one-pair-byte-provider-spec/v1",
"status":"INACTIVE_METADATA_ONLY_NOT_EXECUTED",
"repository":"taco-jpg/p196-algorithm",
"authority":{"count":648,"core_file":"core648.json","publication":"35140bf2cf784c4ca07e205987eef18fd2f9aa16",**pins["core648.json"],"accepted_ordinal":614,"original_acceptance_commit":"0e0cced1c4187a368dc22d7c8f779457e7f69860"},
"pair":pair,
"artifact":{"id":artifact["id"],"name":artifact["name"],"size_in_bytes":artifact["size_in_bytes"],"sha256":artifact["digest"].removeprefix("sha256:"),"workflow_run":artifact["workflow_run"],"metadata_snapshot_only":True,"live_availability_claim":False},
"selected_pairs":1,"selected_members":2,"selected_total_bytes":404337,
"limits":{"whole_archive_bytes":906168025,"maximum_archive_members":10000,"maximum_archive_expanded_bytes":2*1024*1024*1024,"maximum_selected_member_bytes":64*1024*1024,"maximum_selected_total_bytes":404337,"whole_archive_names":"All entries must have canonical POSIX relative names and be unique.","nested_archive_opens":0,"other_member_body_opens":0},
"member_identity":{"mode":"UNIQUE_CANONICAL_ORIGINAL_WORK_SUFFIX_AND_ADJACENT_PAIR","full_zip_prefix_observed":False,"crc32_previously_observed":False,"archive_member_modes_observed":False,"rule":"Verify the exact enclosing archive before directory enumeration. Require one exact object suffix and one source suffix under the same observed prefix. Open only those two regular unencrypted members, verify exact sizes and accepted hashes, and record full names, CRCs, and raw archive modes only after observation."},
"original_proof_custody":{"run":51961823804,"job":160656589352,"attempt":1,"head":"8a805dbaf1d1691e74715eb29d3ababb530b69e0","original_job_log":"PERMANENTLY_CLOSED_NO_ACCESS","recompile":False,"replay":False,"reassess_acceptance":False},
"download_destination":"P196_Original614_51961823804.zip",
"receipt_file":"copy_receipt.json","member_manifest_file":"selected614_members.json",
"future_gate":{"ready_for_new_proof_gate":False,"then_current_catalog_comparison_required":True,"required_tuple_fields":["module","imports","source_sha256","object_sha256"],"required_ordinal":614,"no_accepted_proof_execution":True,"root_owns_any_future_activation":True},
"input_pins":pins,
"adopted_copy_implementation":{"source_git":"8fa391adeac3d63e6efe0a0dff7272077698bca7","source_sha256":"69da6f6b51fd24f3cbdbfb9a660502b2c046b965d283296c6bc4bf16196d2845","complete_root_peer_sha256":"a4941132ea56ca3efa28820736aa075c06bdb2172c87a7d2f08ac0c595ca3aaa","literal_utility_bodies":8,"literal_historical_downloader_sha256":pins["historical_inventory_downloader.py"]["sha256"]}
}
for kind,ext,index in (("source",".lean",-1),("object",".olean",-2)):
 absolute=accept["original"]["compile"]["command"][index]
 relative=module.replace(".","/")+ext
 suffix="p196_native614_raw_target/lean/"+relative
 assert absolute=="/home/runner/work/_temp/"+suffix
 spec[kind]={"relative":relative,"original_absolute_path":absolute,"archive_suffix":suffix,"bytes":accept[kind+"_bytes"],"sha256":pair[kind+"_sha256"],"full_archive_member":None,"crc32":None,"archive_mode":None}
assert spec["source"]["bytes"]==7137 and spec["object"]["bytes"]==397200
(OUT/"copy614_spec.json").write_text(jt(spec))
(OUT/"copy_input_manifest.json").write_text(jt({"schema":"p196-original614-provider-pinned-inputs/v1","inputs":pins,"spec":pin(jt(spec))}))
peer=ROOT/"library_version2_prior_payload/ffba_pending_research/native621_prepared32/original616-selected285-byte-provider-20261223/adopted_peers/original609_root_peer.json"
pb=peer.read_bytes();assert pin(pb)["sha256"]=="a4941132ea56ca3efa28820736aa075c06bdb2172c87a7d2f08ac0c595ca3aaa"
(OUT/"author_packet/adopted_original609_root365.json").write_bytes(pb)
print(jt({"spec":pin(jt(spec)),"inputs":pins,"selected_total":404337,"complete_prior_peer":pin(pb)}))
