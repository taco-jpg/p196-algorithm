"""Seal complete native631 metadata and review inputs; no remote/native action."""
from common import *
validation=read_json(ROOT/'preparation/author_validation.json')
require(validation['status']=='PASS' and validation['failed']==0 and REPAIR_PEER is not None,'Completed static validation and source peer required')
plan=read_json(ROOT/'controls/target_plan.json');spec=read_json(ROOT/'provider/copy630_spec.json')
execution=read_json(ROOT/'preparation/execution_delta.json');provider_delta=read_json(ROOT/'provider/source_delta.json')
def pin(p):
 r=identity(p.read_bytes());return {'bytes':r['bytes'],'sha256':r['sha256'],'computed_git_blob':r['git_blob']}
scope={'targets':18,'audits':88,'accepted_pairs':300,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'selected_source_object_files':600,'selected_pair_bytes':PAIR_BYTES,'selected_bodies_with_runtime':601,'selected_bytes_with_runtime':TOTAL_BYTES}
put('preparation/history/failedfb88.lean',text(OLD/'controls/source/RootEightPhaseFortyThreeTwoZeroFollowing.lean'))
put('preparation/history/two_zero_following_three_clear_delta.json',text(REPAIR_DIR/'proof_delta.json'))
put('preparation/history/two_zero_following_author_binding.json',text(REPAIR_DIR/'LOCAL_BINDING.json'))
put('preparation/history/prior_sealed_packet.json',OLD_BINDING_TEXT)
put('preparation/adopted_source_author/COMPLETE_AUTHOR_MAP.json',text(REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json'))
put('preparation/source_repair_authority.json',{'source':pin(ROOT/'controls/source/RootEightPhaseFortyThreeTwoZeroFollowing.lean'),'author_map':{'local_path':str(REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json'),**pin(REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json')},'author_checks':140,'independent_peer':REPAIR_PEER,'preservation':'Three explicit-name clear insertions in one existing public theorem body; all original five omega calls, five full headers, four other bodies, trace, alias, imports, options and four audits are literal. Clear scopes are confined to local have proofs, retaining the outer full physical parent.','failedfb88':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'position':7,'compiler_exit':1,'diagnostic':'Three deterministic4M heartbeat timeouts, followed by three cascade diagnostics.','checker_started':False,'original_log':'PERMANENTLY_CLOSED'},'draft_history':'Unexecuted fa404 wildcard-clear draft preserved in full author map; replaced before seal by the explicit-name10c4 source.','current_native_status':'UNCOMPILED_NO_PERFORMANCE_CLAIM','root_scope_peer_label':'Root scope was frozen before source-peer completion; its exact bytes are retained and this attachment records subsequent full Root48 PASS.'})
put('preparation/scope_migration_checklist.json',{'scope':scope,'current_accepted_authority':635,'previous_authority':629,'accepted_prefix_ordinals':list(range(630,636)),'artifact':spec['artifact'],'expanded_bound':ARTIFACT_BYTES,'minimum_disk_free':MINIMUM_FREE,'executed_original_staged_root':MAIN_ROOT,'historical_runtime_suffix':RUNTIME_SUFFIX,'new_provider_work_child':NEW_PROVIDER_WORK,'new_target_work_child':NEW_TARGET_WORK,'download_basename':DOWNLOAD_NAME,'provider_receipt_expected':plan['providers'][0]['receipt_expected'],'native_resources_literal':plan['resources'],'old8_to24_records_and_sources_literal':True,'additional_research_source_count':0,'actual_base_workflow_count':63,'expected_candidate_workflow_count':64,'upload_exclusion':read_json(ROOT/'preparation/upload_exclusion.json'),'prefix_and_crc':'UNOBSERVED_UNTIL_ROOT_AUTHORIZED_PROVIDER'})
put('preparation/AUTHOR_REPORT.json',{'schema':'p196-native631-static-author-report/v1','date':'2026-12-23','status':'COMPLETE_STATIC_AUTHOR_CHECKS_INDEPENDENT_CONTROL_PEER_REQUIRED','scope':scope,'current_authority':635,'candidate_parent':AUTHORITY_COMMIT,'candidate_parent_tree':AUTHORITY_TREE,'source_rule':'Only old630 target7 changes to10c4. Old630 targets8-24 and complete target records remain literal. Six accepted original630 prefix objects are input bytes only.','provider_changed_lines':len(provider_delta['line_inverse']['edits']),'harness_changed_lines':len(execution['files']['run_new_targets.py']['edits']),'runtime_changed_lines':len(execution['files']['restore_runtime36.py']['edits']),'workflow_changed_lines':len(execution['files']['workflow.template.yml.txt']['edits']),'all_whole_forward_inverses_exact':True,'new_upload_exclusions_added':0,'actual_ancestry':{'root_observation':pin(ROOT/'preparation/root_authority/actual_base63_workflow_inventory.json'),'inherited_workflows':63,'expected_total_after_one_new631':64,'executed630_workflow_present':True,'executed628_workflow_absent':True,'final_candidate_authentication_owner':'Root'},'unchanged':'Builder, installer, downloader, preflight, actions, native guards, stop/failure rules, upload-exclusion mechanism and complete original-result projection.','adopted_full_control_peers':{'native630_cap_checks':2871,'complete_execution_path_findings':24,'root_gate_checks':1655,'full_reports_read':True},'adopted_source_repair_peer':REPAIR_PEER,'checks':validation['checks'],'failed':0,'remaining_root_work':'Independent complete control delta review; actual final candidate and63 inherited workflows plus new631; branch exclusion gate; sole activation and original intake.','execution':{'subject_import':0,'provider':0,'payload':0,'archive':0,'lean':0,'checker':0,'native':0,'original_endpoint':0,'ref':0}})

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
    return {"schema":"p196-native631-section-manifest/v1","section":section,"publication_prefix":prefixes[section],"status":"INACTIVE_CURRENT_CONTROL_REVIEW_PENDING","files":[{"path":name,**pin(ROOT/section/name)} for name in values],"file_count_excluding_manifest":len(values),"bytes_excluding_manifest":sum(len(v.encode()) for v in values.values()),"native_or_ref_actions":0}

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
put("preparation/sparse_checkout_attachment_readback.json",{"schema":"p196-native631-actual-sparse-sibling-readback/v1","files":attached,"file_count":len(attached),"all_exact":True,"subject_execution":False})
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
    "schema":"p196-native631-complete-local-author-binding/v1","date":"2026-12-23","status":"INACTIVE_COMPLETE_PACKET_INDEPENDENT_CONTROL_REVIEW_REQUIRED","repository":"taco-jpg/p196-algorithm","local_root":str(ROOT),
    "candidate":{"parent":AUTHORITY_COMMIT,"parent_tree":AUTHORITY_TREE,"branch":BRANCH,"workflow_path":WORKFLOW_PATH,"inherited_workflows":63,"expected_total_with_one_new_workflow":64,"ref_created":False,"final_candidate_activation_intake_owner":"Root"},
    "scope":scope,"authority":{"accepted_count":635,"publication":AUTHORITY_COMMIT,"core":pin(ROOT/"controls/core635.json")},
    "artifact":{"id":ARTIFACT_ID,"run":ORIGINAL_RUN,"job":ORIGINAL_JOB,"bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA,"expanded_member_bound":ARTIFACT_BYTES,"member_count_limit":10000,"proof_member_limit":67108864},
    "provider":{"source":pin(ROOT/"provider/copy_original630_selected300.py"),"spec":pin(ROOT/"provider/copy630_spec.json"),"selection":pin(ROOT/"provider/selected300_pairs.json"),"whole_inverse":pin(ROOT/"provider/source_delta.json")},
    "controls":{name:pin(ROOT/"controls"/path) for name,path in {"harness":"run_new_targets.py","runtime":"restore_runtime36.py","workflow":"workflow.template.yml.txt","manifest":"controls_manifest.json","plan":"target_plan.json","closure":"accepted300_closure.json"}.items()},
    "validation":{"author":pin(ROOT/"preparation/author_validation.json"),"checks":validation["checks"],"failed":0,"sparse_preview_files":len(attached)},
    "source_byte_identity_frozen":True,"resource_mechanisms_unchanged":True,"git_ids_computed_not_claimed_published":True,
    "files":rows,"exact_file_count":len(rows),"exact_file_bytes":sum(row["bytes"] for row in rows),
    "sections":[{"section":section,"prefix":prefixes[section],"files":len(data["files"]),"bytes":sum(len(v.encode()) for v in data["files"].values())} for section,data in sections.items()],
    "execution":{"provider":0,"payload":0,"archive":0,"native":0,"compiler":0,"checker":0,"original_endpoint":0,"workflow_activation":0,"ref":0},
}
binding_text = js(binding)
put("LOCAL_BINDING.json",binding_text)
packet = {"schema":"p196-native631-complete-provider-control-recovery-map/v1","date":"2026-12-23","repository":"taco-jpg/p196-algorithm","author":"environment_recovery","status":binding["status"],"all_file_texts_complete":True,"binding":binding,"binding_text":binding_text,"binding_identity":pin(ROOT/"LOCAL_BINDING.json"),"sections":sections,"delivery":"Complete local text map. No remote publication, workflow activation or ref action."}
put("COMPLETE_RECOVERY_MAP.json",packet)
actual = read_json(ROOT/"COMPLETE_RECOVERY_MAP.json")
require(actual["binding_text"]==text(ROOT/"LOCAL_BINDING.json"), "Final binding readback")
for section,data in actual["sections"].items():
    for name,value in data["files"].items():
        require(value.encode()==(ROOT/section/name).read_bytes(), "Final complete map readback")
print(js({"root":str(ROOT),"binding":pin(ROOT/"LOCAL_BINDING.json"),"map":pin(ROOT/"COMPLETE_RECOVERY_MAP.json"),"files":len(rows),"file_bytes":binding["exact_file_bytes"],"sparse_files":len(attached),"checks":validation["checks"],"scope":scope}))
