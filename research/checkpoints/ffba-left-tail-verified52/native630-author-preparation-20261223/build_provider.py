"""Generate inactive original629 byte-copy inputs from executed629 metadata."""
from common import *

old_spec_text = text(OLD/"provider/copy628_spec.json")
old_spec = json.loads(old_spec_text)
old_source = text(OLD/"provider/copy_original628_selected293.py")
inputs = {
    "core629.json":CORE_TEXT,
    "original629_acceptance.json":ACCEPTANCE_TEXT,
    "retained_artifact_metadata.json":text(INTAKE/"artifact_metadata.json"),
    "original629_target_plan.json":OLD_PLAN_TEXT,
    "prior_selected293_pairs.json":OLD_SELECTED_TEXT,
    "prior_copy628_spec.json":old_spec_text,
    "selected294_pairs.json":js(SELECTED),
    "historical_inventory_downloader.py":text(OLD/"controls/historical_inventory_downloader.py"),
    "evidence/original_workflow.yml.txt":text(OLD/"controls/workflow.template.yml.txt"),
    "evidence/original_run_new_targets.py.txt":text(OLD/"controls/run_new_targets.py"),
    "evidence/original_restore_runtime36.py.txt":text(OLD/"controls/restore_runtime36.py"),
    "evidence/original_candidate_binding.json":text(INTAKE/"root_candidate_binding.json"),
    "history/copy_original628_selected293.py":old_source,
    "adopted_peers/native629_cap_full_review.json":text(INTAKE/"adopted_cap_control_review.json"),
    "adopted_peers/native629_ancestry61_cap_review.json":text(INTAKE/"adopted_ancestry61_cap_review.json"),
    "adopted_peers/native629_root_gate.json":text(INTAKE/"adopted_root_gate.json"),
    "root_authority/ROOT_SCOPE.json":SCOPE_TEXT,
    "root_authority/accepted294_closure.json":CLOSURE_TEXT,
}
authorization = {
    "schema":"p196-original629-exact-transport-authorization/v1",
    "status":"INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED",
    "authority":"Root fixed native630 scope authorizes preparation for this exact original629 artifact under the preserved artifact-specific enclosing-size expansion guard. No current download, provider, native, original-log or ref action.",
    "artifact_id":ARTIFACT_ID,"artifact_bytes":ARTIFACT_BYTES,"artifact_sha256":ARTIFACT_SHA,
    "max_expanded_member_bytes":ARTIFACT_BYTES,"max_members":10000,"proof_member_max_bytes":67108864,
    "selected_pairs":294,"selected_pair_bytes":PAIR_BYTES,"selected_member_bodies":589,"selected_total_bytes":TOTAL_BYTES,
    "proof_guards_unchanged":OLD_PLAN["resources"],
    "upload_only_rule":"Continue the executed single exact enclosing-ZIP upload exclusion at the new provider destination. No deletion; copied inputs, runtime ZIP, controls and all original evidence remain.",
}
inputs["transport_bound_authorization.json"] = js(authorization)
artifact = json.loads(inputs["retained_artifact_metadata.json"])["artifacts"][0]
require(artifact["id"]==ARTIFACT_ID and artifact["size_in_bytes"]==ARTIFACT_BYTES and artifact["digest"]=="sha256:"+ARTIFACT_SHA, "Original629 artifact metadata")
require(artifact==SCOPE["original629_artifact"], "Exact Root artifact observation")
runtime = copy.deepcopy(old_spec["auxiliary_runtime_archive"])
runtime["archive_suffix"] = RUNTIME_SUFFIX
runtime["original_absolute_path"] = "/home/runner/work/_temp/"+RUNTIME_SUFFIX
spec = {
    "schema":"p196-original629-selected294-byte-provider-spec/v1","status":"INACTIVE_METADATA_ONLY_NOT_EXECUTED",
    "artifact":{"id":ARTIFACT_ID,"size_in_bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA,"workflow_run":artifact["workflow_run"]},
    "authority":{"accepted_count":629,"core_sha256":CORE_SHA,"accepted_publication":AUTHORITY_COMMIT},
    "original":{"run":ORIGINAL_RUN,"job":ORIGINAL_JOB,"attempt":1,"head":ORIGINAL_HEAD,"tree":CANDIDATE["tree"],"original_log_acquisition":"PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER","acceptance_sha256":identity(ACCEPTANCE_TEXT)["sha256"],"successful_prefix_ordinals":[629],"failed_target_position":2,"no_failed_target_object_selected":True},
    "selected_pairs":294,"selected_source_object_members":588,"selected_pair_bytes":PAIR_BYTES,
    "selected_manifest":{"path":"selected294_pairs.json",**identity(inputs["selected294_pairs.json"])},
    "selected_groups":{"ORIGINAL629_SELECTED293_INPUT":293,"ORIGINAL629_ACCEPTED_PREFIX_TARGET":1},
    "auxiliary_runtime_archive":runtime,"selected_total_bytes":TOTAL_BYTES,"opened_member_body_limit":589,
    "member_identity":{**copy.deepcopy(old_spec["member_identity"]),"reviewed_work_roots":[MAIN_ROOT,RUNTIME_SUFFIX.rsplit("/",1)[0]],"scope":"Only the fixed588 accepted source/object bodies and one exact saved runtime ZIP body may be opened. No original log or other nested archive body is opened."},
    "guards":{**copy.deepcopy(old_spec["guards"]),"max_archive_expanded_bytes":ARTIFACT_BYTES,"transport_disk_free_minimum_bytes":MINIMUM_FREE},
    "explicit_transport_bound_delta":{
        "prior_provider_sha256":identity(old_source)["sha256"],"prior_expanded_bytes":old_spec["guards"]["max_archive_expanded_bytes"],"new_expanded_bytes":ARTIFACT_BYTES,
        "new_bound_equals_exact_enclosing_artifact_bytes":True,"executed_upload_compression_level":0,"authority":authorization["authority"],"authorization_file":"transport_bound_authorization.json",
        "excluded_enclosing_original628_zip":{"archive_suffix":"p196_native629_original628_copy293/P196_Original628_52006601934.zip","expected_bytes":934934469,"excluded_by_executed_upload":True,"body_open_or_extraction_allowed":False},
        "proof_guards":copy.deepcopy(old_spec["explicit_transport_bound_delta"]["proof_guards"]),
    },
    "input_pins":{name:identity(value) for name,value in inputs.items()},
}
spec_text = js(spec)
strings = {
    "p196_native628_target_pairs_remaining":"p196_native629_triple_sources_remaining",
    "p196_native628_original627_copy292":"p196_native629_original628_copy293",
    "P196_Original628_52006601934.zip":DOWNLOAD_NAME,
    "prior_selected292_pairs":"prior_selected293_pairs","prior_copy627_spec":"prior_copy628_spec",
    "ORIGINAL628_SELECTED292_INPUT":"ORIGINAL629_SELECTED293_INPUT",
    "ORIGINAL628_ACCEPTED_PREFIX_TARGET":"ORIGINAL629_ACCEPTED_PREFIX_TARGET",
    "selected293":"selected294","Selected293":"Selected294","SELECTED293":"SELECTED294","Exact293":"Exact294",
    "prior292":"prior293","copy628":"copy629","core628":"core629",
    "original628":"original629","Original628":"Original629","ORIGINAL628":"ORIGINAL629",
    "original627":"original628","Original627":"Original628","ORIGINAL627":"ORIGINAL628",
    "Original26 plan scope":"Original25 plan scope",
    old_spec["authority"]["core_sha256"]:CORE_SHA,
    identity(old_spec_text)["sha256"]:identity(spec_text)["sha256"],
    old_spec["artifact"]["sha256"]:ARTIFACT_SHA,
    old_spec["original"]["head"]:ORIGINAL_HEAD,
}
numbers = {
    17935010808:ARTIFACT_ID,934934469:ARTIFACT_BYTES,52006601934:ORIGINAL_RUN,160798928169:ORIGINAL_JOB,
    628:629,627:628,292:293,293:294,586:588,587:589,
    181483281:185330882,185330882:PAIR_BYTES,745747460:TOTAL_BYTES,26:25,107:105,
}
source = integer_map(literal_map(old_source,strings),numbers)
require('"ORIGINAL629_SELECTED293_INPUT": 293, "ORIGINAL629_ACCEPTED_PREFIX_TARGET": 1' in source, "Exact293 plus one provenance")
require('acceptance["accepted_ordinals"] == [629]' in source and 'core["pairs"][628:629]' in source, "One new accepted629 tuple")
for literal in ['RUNTIME_SUFFIX = "'+RUNTIME_SUFFIX+'"','MAIN_ROOT = "'+MAIN_ROOT+'"','download = work / "'+DOWNLOAD_NAME+'"']:
    require(literal in source, "Exact runtime/root/download token")
for name,value in inputs.items():
    put("provider/"+name,value)
put("provider/copy629_spec.json",spec_text)
put("provider/copy_original629_selected294.py",source)
put("provider/source_delta.json",{
    "schema":"p196-native630-provider-whole-line-delta/v1","status":"INACTIVE_STATIC_PREPARATION_ONLY",
    "baseline":{"commit":ORIGINAL_HEAD,"source":identity(old_source)},"current":identity(source),
    "line_inverse":line_inverse(old_source,source),
    "actual_changes":"Only exact accepted629 authority, one accepted prefix input,294 selection, original629 artifact/layout, explicit artifact-specific transport bound and matching custody labels. Downloader, canonical paths, type checks, suffix discovery, hashes, copies and failure behavior remain literal.",
    "unchanged_utility_names":["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"],
    "runtime_source_suffix_is_historical_literal":RUNTIME_SUFFIX,"subject_execution":False,
})
put("provider/README.md", "# Original629 selected294 byte provider\n\nInactive copy-only preparation for the exact original629 artifact. Restore294 accepted629 source/object pairs and the exact saved runtime ZIP; open only589 selected bodies. Original logs remain closed. The enclosing ZIP is authenticated once under an exact943418171-byte enclosing/expanded bound. Discovery of the common member prefix and CRCs remains deferred to the authorized copy. No provider or proof process has run during preparation.\n")
print(js({"provider":identity(source),"spec":identity(spec_text),"selection":identity(inputs["selected294_pairs.json"]),"changed_lines":len(line_inverse(old_source,source)["edits"]),"pairs":294,"proof_bytes":PAIR_BYTES,"total_bytes":TOTAL_BYTES}))
