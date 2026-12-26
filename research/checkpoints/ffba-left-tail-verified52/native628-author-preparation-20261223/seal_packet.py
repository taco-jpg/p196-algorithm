"""Seal exact local metadata/source bytes; no subject execution."""
from common import *

validation=read_json(ROOT/"preparation/author_validation.json")
require(validation["status"]=="PASS" and not validation["failed"],"Author checks")
plan=read_json(ROOT/"controls/target_plan.json")
spec=read_json(ROOT/"provider/copy627_spec.json")
delta=read_json(ROOT/"preparation/execution_delta.json")
provider_delta=read_json(ROOT/"provider/source_delta.json")
parent=read_json(ROOT/"preparation/current_candidate_parent.json")
def pin(p):
    d=identity(p.read_bytes())
    return {"bytes":d["bytes"],"sha256":d["sha256"],"computed_git_blob":d["git_blob"]}
scope={"targets":26,"audits":107,"accepted_pairs":292,"source_bytes":341281,
       "selected_source_object_files":584,"selected_pair_bytes":181483281,
       "selected_bodies_with_runtime":585,"selected_bytes_with_runtime":741899859}
put("preparation/history/failed5fe6.lean",text(OLD/"controls/source/RootEightPhaseFortyThreeThreeTargetPairs.lean"))
for name in ["target_pairs_567c_delta.json","target_pairs_source_publication_binding.json","original_target_pairs_full_tail_peer.json"]:
    put("preparation/history/"+name,RECOVERED["files"]["history/"+name])
readme=ROOT/"preparation/evidence/upload_action_README.md"
require(pin(readme)["sha256"]=="cf05549d2210a40836e71b2ff323ae9b8f2658513c41d2caffcfe54931c7ed33","Pinned upload documentation")
put("preparation/upload_action_contract.json",{
    "repository":"actions/upload-artifact","commit":"ea165f8d65b6e75b540449e92b4886f43607fa02",
    "path":"README.md","blob":"507f6e1091bc4f3ad1d49aea5410be8e59fe0455","source":pin(readme),
    "section":"Upload using Multiple Paths and Exclusions",
    "contract":"The pinned action supports negative path entries and absolute paths; exclusions do not change the artifact-root calculation. The new exclusion is one exact downloaded ZIP path, with no wildcard.",
    "scope":"Upload only. The local enclosing ZIP and retained upstream artifact are not deleted."})
put("preparation/source_repair_authority.json",{
    "source":pin(ROOT/"controls/source/RootEightPhaseFortyThreeThreeTargetPairs.lean"),
    "author_commit":"d2118f800c2dd88e21630b73c201bcde00e97888",
    "author_binding_git":"a1edd6984f49aa39e49a9aa4c9a0fd40b5e0e3ae","author_checks":143,
    "independent_peer_commit":"0d0920ce924c14bebdc72e55d3613bdc1944ac48",
    "independent_peer":pin(ROOT/"controls/adopted_peers/target_01_repair_cap_peer.json"),
    "independent_checks":140,"root_adopted_at":"d95e1b7c0e3ec1a0664f20aec93e164d81bbf1b5",
    "preservation":"Seven proof edits in three bodies; all interfaces/predicates/audits and the complete physical wrapper remain unchanged.",
    "failed5fe6":{"run":ORIGINAL_RUN,"position":2,"compile_exit":1,"checker_started":False,"log":"PERMANENTLY_CLOSED"},
    "intermediate166c":"Unexecuted source history retained in d211; not a native failure.",
    "current_native_status":"UNCOMPILED_NO_PERFORMANCE_CLAIM"})
put("preparation/scope_migration_checklist.json",{
    "scope":scope,"accepted_authority":627,"accepted_prefix_ordinals":[627],
    "previous_accepted_authority":626,"artifact":spec["artifact"],
    "expanded_bound":ARTIFACT_BYTES,"minimum_disk_free":5603649209,
    "executed_original_staged_root":MAIN_ROOT,"exact_saved_runtime_suffix":RUNTIME_SUFFIX,
    "new_provider_work_child":NEW_PROVIDER_WORK,"download_basename":DOWNLOAD_NAME,
    "provider_receipt_expected":plan["providers"][0]["receipt_expected"],
    "native_resources_literal":plan["resources"],
    "old3_to27_literal":True,"canceled_preventive_source_changes":True,
    "upload_exclusion":read_json(ROOT/"preparation/upload_exclusion.json"),
    "prefix_and_crc":"Unobserved; discovered only in Root's authorized exact-byte copy."})
put("preparation/AUTHOR_REPORT.json",{
    "schema":"p196-native628-static-author-report/v1","date":"2026-12-23",
    "status":"COMPLETE_STATIC_AUTHOR_CHECKS_PENDING_INDEPENDENT_DELTA_REVIEW",
    "scope":scope,"current_authority":627,"candidate_parent":parent,
    "source_rule":"Only old627 target2 changes to567c; old3-27 remain literal, including14/15/25.",
    "provider_changed_lines":len(provider_delta["line_inverse"]["edits"]),
    "harness_changed_lines":len(delta["files"]["run_new_targets.py"]["edits"]),
    "runtime_changed_lines":len(delta["files"]["restore_runtime36.py"]["edits"]),
    "workflow_metadata_changed_lines":len(delta["files"]["workflow.template.yml.txt"]["metadata_line_inverse_before_single_insertion"]["edits"]),
    "upload_only_insertions":1,"all_whole_inverses_exact":True,
    "unchanged":"Builder, installer, downloader, preflight, action pins, native resources, failure stop and full original projection.",
    "adopted_full_reviews":{"executed627_cap":2880,"new567c_cap":140},
    "checks":validation["checks"],"failed":0,
    "history":"The unexecuted provider-generation draft is preserved. Its numeric-token formatting and stale PASS-label findings were corrected before sealing.",
    "remaining_root_work":"Independent delta review; final actual candidate and61 inherited trigger exclusions; sole activation and original intake.",
    "execution":{"subject_import":0,"provider":0,"payload":0,"archive":0,"lean":0,"checker":0,"native":0,"original_log":0,"ref":0}})
prefixes={"provider":PREFIX+PROVIDER_PREFIX,"controls":PREFIX+CONTROL_PREFIX,"preparation":PREFIX+PREP_PREFIX}
def files(section,include_manifest=True):
    out={}
    for p in sorted((ROOT/section).rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts: continue
        name=p.relative_to(ROOT/section).as_posix()
        if name=="SECTION_MANIFEST.json" and not include_manifest: continue
        out[name]=p.read_text(encoding="utf-8")
    return out
def manifest(section):
    f=files(section,False)
    return {"schema":"p196-native628-section-manifest/v1","section":section,
      "publication_prefix":prefixes[section],"status":"INACTIVE_CURRENT_REVIEW_PENDING",
      "files":[{"path":n,**pin(ROOT/section/n)} for n in f],
      "file_count_excluding_manifest":len(f),"bytes_excluding_manifest":sum(len(v.encode()) for v in f.values()),
      "native_or_ref_actions":0}
for section in ["provider","controls"]:
    put(section+"/SECTION_MANIFEST.json",manifest(section))

preview=ROOT/"sparse_checkout_preview"; attached=[]
for section in ["provider","controls"]:
    for name,value in files(section).items():
        dest=preview/prefixes[section]/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes((ROOT/section/name).read_bytes())
        require(dest.read_bytes()==(ROOT/section/name).read_bytes(),"Sparse sibling exact")
        attached.append({"section":section,"publication_path":prefixes[section]+"/"+name,
                         "local_preview_path":str(dest),**pin(dest)})
put("preparation/sparse_checkout_attachment_readback.json",{
    "schema":"p196-native628-actual-sparse-sibling-readback/v1","files":attached,
    "file_count":len(attached),"all_exact":True,"subject_execution":False})
put("preparation/SECTION_MANIFEST.json",manifest("preparation"))
rows=[]; sections={}
for section in ["provider","controls","preparation"]:
    values=files(section)
    sections[section]={"prefix":prefixes[section],"files":values}
    for name,value in values.items():
        p=ROOT/section/name
        require(value.encode()==p.read_bytes(),"Complete text readback")
        rows.append({"section":section,"path":name,"local_path":str(p),**pin(p)})
binding={"schema":"p196-native628-complete-local-author-binding/v1","date":"2026-12-23",
 "status":"INACTIVE_COMPLETE_PACKET_INDEPENDENT_DELTA_REVIEW_PENDING",
 "repository":"taco-jpg/p196-algorithm","local_root":str(ROOT),
 "candidate":{"parent":parent["commit"],"tree":parent["tree"],"branch":BRANCH,
              "inherited_workflows":61,"ref_created":False,"final_candidate_activation_intake_owner":"Root"},
 "scope":scope,"authority":{"accepted_count":627,"publication":AUTHORITY_COMMIT,"core":pin(ROOT/"controls/core627.json")},
 "artifact":{"id":ARTIFACT_ID,"run":ORIGINAL_RUN,"job":ORIGINAL_JOB,"bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA,
             "expanded_member_bound":ARTIFACT_BYTES,"member_count_limit":10000,"proof_member_limit":67108864},
 "provider":{"source":pin(ROOT/"provider/copy_original627_selected292.py"),
             "spec":pin(ROOT/"provider/copy627_spec.json"),"selection":pin(ROOT/"provider/selected292_pairs.json"),
             "whole_inverse":pin(ROOT/"provider/source_delta.json")},
 "controls":{n:pin(ROOT/"controls"/p) for n,p in {
     "harness":"run_new_targets.py","runtime":"restore_runtime36.py","workflow":"workflow.template.yml.txt",
     "manifest":"controls_manifest.json","plan":"target_plan.json","closure":"accepted292_closure.json"}.items()},
 "validation":{"author":pin(ROOT/"preparation/author_validation.json"),"checks":validation["checks"],
               "failed":0,"sparse_preview_files":len(attached)},
 "source_byte_identity_frozen":True,"resource_mechanisms_unchanged":True,
 "section_git_ids_are_computed_not_claimed_published":True,
 "files":rows,"exact_file_count":len(rows),"exact_file_bytes":sum(r["bytes"] for r in rows),
 "sections":[{"section":s,"prefix":prefixes[s],"files":len(d["files"]),
              "bytes":sum(len(v.encode()) for v in d["files"].values())} for s,d in sections.items()],
 "execution":{"provider":0,"payload":0,"archive":0,"native":0,"compiler":0,"checker":0,
              "original_log":0,"workflow_activation":0,"ref":0}}
binding_text=js(binding); put("LOCAL_BINDING.json",binding_text)
packet={"schema":"p196-native628-complete-provider-control-recovery-map/v1","date":"2026-12-23",
 "repository":"taco-jpg/p196-algorithm","author":"environment_recovery","status":binding["status"],
 "all_file_texts_complete":True,"binding":binding,"binding_text":binding_text,
 "binding_identity":pin(ROOT/"LOCAL_BINDING.json"),"sections":sections,
 "delivery":"Complete local text map. No remote tree, commit, workflow or ref publication is claimed."}
put("COMPLETE_RECOVERY_MAP.json",packet)
actual=read_json(ROOT/"COMPLETE_RECOVERY_MAP.json")
require(actual["binding_text"]==(ROOT/"LOCAL_BINDING.json").read_text(),"Exact binding readback")
for section,data in actual["sections"].items():
    for name,value in data["files"].items():
        require(value.encode()==(ROOT/section/name).read_bytes(),"Final complete-map readback")
print(js({"root":str(ROOT),"binding":pin(ROOT/"LOCAL_BINDING.json"),
 "map":pin(ROOT/"COMPLETE_RECOVERY_MAP.json"),"files":len(rows),
 "file_bytes":binding["exact_file_bytes"],"sparse_files":len(attached),
 "checks":validation["checks"],"scope":scope}))

