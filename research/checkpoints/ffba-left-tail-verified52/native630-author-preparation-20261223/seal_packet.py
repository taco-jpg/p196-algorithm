"""Seal full local native630 text/metadata; no remote or native action."""
from common import *

validation = read_json(ROOT/"preparation/author_validation.json")
require(validation["status"]=="PASS" and validation["failed"]==0 and REPAIR_PEER is not None, "Complete repair peer and author validation required")
plan = read_json(ROOT/"controls/target_plan.json")
spec = read_json(ROOT/"provider/copy629_spec.json")
execution = read_json(ROOT/"preparation/execution_delta.json")
provider_delta = read_json(ROOT/"provider/source_delta.json")

def pin(path):
    value = identity(path.read_bytes())
    return {"bytes":value["bytes"],"sha256":value["sha256"],"computed_git_blob":value["git_blob"]}

scope = {"targets":24,"audits":103,"accepted_pairs":294,"source_bytes":sum(t["source_bytes"] for t in TARGETS),"selected_source_object_files":588,"selected_pair_bytes":PAIR_BYTES,"selected_bodies_with_runtime":589,"selected_bytes_with_runtime":TOTAL_BYTES}
repair_root = BASE/"prefix_ports_repair54d"
put("preparation/history/failed54d.lean",text(OLD/"controls/source/RootEightPhaseFortyThreeThreePrefixPorts.lean"))
put("preparation/history/prefix_ports_one_body_delta.json",text(repair_root/"proof_delta.json"))
put("preparation/history/prefix_ports_author_binding.json",text(repair_root/"author_packet/LOCAL_BINDING.json"))
put("preparation/history/prior_sealed_packet.json",text(OLD/"LOCAL_BINDING.json"))
put("preparation/source_repair_authority.json",{
    "source":pin(ROOT/"controls/source/RootEightPhaseFortyThreeThreePrefixPorts.lean"),
    "author_map":{"local_path":str(repair_root/"COMPLETE_AUTHOR_MAP.json"),**pin(repair_root/"COMPLETE_AUTHOR_MAP.json")},
    "author_checks":427,"independent_peer":REPAIR_PEER,
    "preservation":"One existing private arithmetic body changes. Five full headers, three predicates, four other bodies, pure alias, both audits, actual maps and complete physical parents are literal.",
    "failed54d":{"run":ORIGINAL_RUN,"job":ORIGINAL_JOB,"position":2,"compiler_exit":1,"diagnostic":"INTERNAL PANIC: out of memory","theorem_line_reported":False,"seconds":374.981142044,"maxrss_kib":8086868,"checker_started":False,"original_log":"PERMANENTLY_CLOSED"},
    "current_native_status":"UNCOMPILED_NO_PERFORMANCE_CLAIM",
    "root_scope_peer_label":"The frozen Root scope was issued before peer completion; the attached exact complete report supplies the later source-review status without rewriting that historical input.",
})
put("preparation/scope_migration_checklist.json",{
    "scope":scope,"current_accepted_authority":629,"previous_authority":628,"accepted_prefix_ordinals":[629],
    "artifact":spec["artifact"],"expanded_bound":ARTIFACT_BYTES,"minimum_disk_free":MINIMUM_FREE,
    "executed_original_staged_root":MAIN_ROOT,"historical_runtime_suffix":RUNTIME_SUFFIX,
    "new_provider_work_child":NEW_PROVIDER_WORK,"new_target_work_child":NEW_TARGET_WORK,"download_basename":DOWNLOAD_NAME,
    "provider_receipt_expected":plan["providers"][0]["receipt_expected"],"native_resources_literal":plan["resources"],
    "old3_to25_records_and_sources_literal":True,"additional_research_source_count":0,
    "actual_base_workflow_count":62,"expected_candidate_workflow_count":63,
    "upload_exclusion":read_json(ROOT/"preparation/upload_exclusion.json"),"prefix_and_crc":"UNOBSERVED_UNTIL_ROOT_AUTHORIZED_PROVIDER",
})
put("preparation/AUTHOR_REPORT.json",{
    "schema":"p196-native630-static-author-report/v1","date":"2026-12-23",
    "status":"COMPLETE_STATIC_AUTHOR_CHECKS_INDEPENDENT_CONTROL_PEER_REQUIRED",
    "scope":scope,"current_authority":629,"candidate_parent":AUTHORITY_COMMIT,"candidate_parent_tree":AUTHORITY_TREE,
    "source_rule":"Only old629 target2 changes to f72e. Old629 targets3-25 and their complete target records remain literal.",
    "provider_changed_lines":len(provider_delta["line_inverse"]["edits"]),
    "harness_changed_lines":len(execution["files"]["run_new_targets.py"]["edits"]),
    "runtime_changed_lines":len(execution["files"]["restore_runtime36.py"]["edits"]),
    "workflow_changed_lines":len(execution["files"]["workflow.template.yml.txt"]["edits"]),
    "all_whole_forward_inverses_exact":True,"new_upload_exclusions_added":0,
    "actual_ancestry":{"root_observation":pin(ROOT/"preparation/root_authority/actual_base62_workflow_inventory.json"),"inherited_workflows":62,"expected_total_after_one_new630":63,"executed629_workflow_present":True,"executed628_workflow_absent":True,"final_candidate_authentication_owner":"Root"},
    "unchanged":"Builder, installer, downloader, preflight, action pins, native resources, stop/failure rules, single upload exclusion mechanism and full original-result projection.",
    "adopted_full_control_peers":{"native629_cap_checks":2291,"complete_execution_path_findings":24,"ancestry_supplement_checks":800,"ancestry_findings":11,"root_gate_checks":877,"full_three_reports_read":True},
    "adopted_source_repair_peer":REPAIR_PEER,"checks":validation["checks"],"failed":0,
    "remaining_root_work":"Independent control delta review; authenticate the actual final candidate,62 inherited workflows plus one new630 and branch exclusions; sole activation and original intake.",
    "execution":{"subject_import":0,"provider":0,"payload":0,"archive":0,"lean":0,"checker":0,"native":0,"original_endpoint":0,"ref":0},
})

prefixes = {"provider":PREFIX+PROVIDER_PREFIX,"controls":PREFIX+CONTROL_PREFIX,"preparation":PREFIX+PREP_PREFIX}
def files(section, include_manifest=True):
    values = {}
    for path in sorted((ROOT/section).rglob("*")):
        if not path.is_file() or "__pycache__" in path.parts:
            continue
        name = path.relative_to(ROOT/section).as_posix()
        if name=="SECTION_MANIFEST.json" and not include_manifest:
            continue
        values[name] = text(path)
    return values

def section_manifest(section):
    values = files(section,False)
    return {"schema":"p196-native630-section-manifest/v1","section":section,"publication_prefix":prefixes[section],"status":"INACTIVE_CURRENT_CONTROL_REVIEW_PENDING","files":[{"path":name,**pin(ROOT/section/name)} for name in values],"file_count_excluding_manifest":len(values),"bytes_excluding_manifest":sum(len(v.encode()) for v in values.values()),"native_or_ref_actions":0}

for section in ["provider","controls"]:
    put(section+"/SECTION_MANIFEST.json",section_manifest(section))
preview = ROOT/"sparse_checkout_preview"
attached = []
for section in ["provider","controls"]:
    for name,value in files(section).items():
        dest = preview/prefixes[section]/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes((ROOT/section/name).read_bytes())
        require(dest.read_bytes()==(ROOT/section/name).read_bytes(), "Sparse sibling exact")
        attached.append({"section":section,"publication_path":prefixes[section]+"/"+name,"local_preview_path":str(dest),**pin(dest)})
put("preparation/sparse_checkout_attachment_readback.json",{"schema":"p196-native630-actual-sparse-sibling-readback/v1","files":attached,"file_count":len(attached),"all_exact":True,"subject_execution":False})
put("preparation/SECTION_MANIFEST.json",section_manifest("preparation"))
rows, sections = [], {}
for section in ["provider","controls","preparation"]:
    values = files(section)
    sections[section] = {"prefix":prefixes[section],"files":values}
    for name,value in values.items():
        path = ROOT/section/name
        require(value.encode()==path.read_bytes(), "Complete text readback")
        rows.append({"section":section,"path":name,"local_path":str(path),**pin(path)})
binding = {
    "schema":"p196-native630-complete-local-author-binding/v1","date":"2026-12-23","status":"INACTIVE_COMPLETE_PACKET_INDEPENDENT_CONTROL_REVIEW_REQUIRED","repository":"taco-jpg/p196-algorithm","local_root":str(ROOT),
    "candidate":{"parent":AUTHORITY_COMMIT,"parent_tree":AUTHORITY_TREE,"branch":BRANCH,"workflow_path":WORKFLOW_PATH,"inherited_workflows":62,"expected_total_with_one_new_workflow":63,"ref_created":False,"final_candidate_activation_intake_owner":"Root"},
    "scope":scope,"authority":{"accepted_count":629,"publication":AUTHORITY_COMMIT,"core":pin(ROOT/"controls/core629.json")},
    "artifact":{"id":ARTIFACT_ID,"run":ORIGINAL_RUN,"job":ORIGINAL_JOB,"bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA,"expanded_member_bound":ARTIFACT_BYTES,"member_count_limit":10000,"proof_member_limit":67108864},
    "provider":{"source":pin(ROOT/"provider/copy_original629_selected294.py"),"spec":pin(ROOT/"provider/copy629_spec.json"),"selection":pin(ROOT/"provider/selected294_pairs.json"),"whole_inverse":pin(ROOT/"provider/source_delta.json")},
    "controls":{name:pin(ROOT/"controls"/path) for name,path in {"harness":"run_new_targets.py","runtime":"restore_runtime36.py","workflow":"workflow.template.yml.txt","manifest":"controls_manifest.json","plan":"target_plan.json","closure":"accepted294_closure.json"}.items()},
    "validation":{"author":pin(ROOT/"preparation/author_validation.json"),"checks":validation["checks"],"failed":0,"sparse_preview_files":len(attached)},
    "source_byte_identity_frozen":True,"resource_mechanisms_unchanged":True,"git_ids_computed_not_claimed_published":True,
    "files":rows,"exact_file_count":len(rows),"exact_file_bytes":sum(row["bytes"] for row in rows),
    "sections":[{"section":section,"prefix":prefixes[section],"files":len(data["files"]),"bytes":sum(len(v.encode()) for v in data["files"].values())} for section,data in sections.items()],
    "execution":{"provider":0,"payload":0,"archive":0,"native":0,"compiler":0,"checker":0,"original_endpoint":0,"workflow_activation":0,"ref":0},
}
binding_text = js(binding)
put("LOCAL_BINDING.json",binding_text)
packet = {"schema":"p196-native630-complete-provider-control-recovery-map/v1","date":"2026-12-23","repository":"taco-jpg/p196-algorithm","author":"environment_recovery","status":binding["status"],"all_file_texts_complete":True,"binding":binding,"binding_text":binding_text,"binding_identity":pin(ROOT/"LOCAL_BINDING.json"),"sections":sections,"delivery":"Complete local text map. No remote publication, workflow activation or ref action."}
put("COMPLETE_RECOVERY_MAP.json",packet)
actual = read_json(ROOT/"COMPLETE_RECOVERY_MAP.json")
require(actual["binding_text"]==text(ROOT/"LOCAL_BINDING.json"), "Final binding readback")
for section,data in actual["sections"].items():
    for name,value in data["files"].items():
        require(value.encode()==(ROOT/section/name).read_bytes(), "Final complete map readback")
print(js({"root":str(ROOT),"binding":pin(ROOT/"LOCAL_BINDING.json"),"map":pin(ROOT/"COMPLETE_RECOVERY_MAP.json"),"files":len(rows),"file_bytes":binding["exact_file_bytes"],"sparse_files":len(attached),"checks":validation["checks"],"scope":scope}))
