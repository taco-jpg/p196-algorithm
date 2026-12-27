"""Seal inactive native634 text inputs. No remote, provider or native action."""
from common import *
validation = read_json(ROOT/'preparation/author_validation.json')
require(validation['status'] == 'PASS' and validation['failed'] == 0 and REPAIR_PEER is not None, 'Static validation and repair peer required')
plan = read_json(ROOT/'controls/target_plan.json'); spec = read_json(ROOT/'provider/copy633_spec.json')
execution = read_json(ROOT/'preparation/execution_delta.json'); provider_delta = read_json(ROOT/'provider/source_delta.json')
def pin(path):
    r = identity(path.read_bytes())
    return {'bytes':r['bytes'],'sha256':r['sha256'],'computed_git_blob':r['git_blob']}
scope = {'targets':8,'audits':39,'accepted_pairs':310,'source_bytes':74064,'selected_source_object_files':620,'selected_pair_bytes':PAIR_BYTES,'selected_bodies_with_runtime':621,'selected_bytes_with_runtime':TOTAL_BYTES}
put('preparation/history/failed_926395.lean',text(OLD/'controls/source/RootEightPhaseFortyThreeSevenPhaseFortyTwoPreimages.lean'))
put('preparation/history/phase42_one_fragment_delta.json',text(REPAIR_DIR/'author_packet/proof_delta.json'))
put('preparation/history/phase42_repair_author_binding.json',text(REPAIR_DIR/'LOCAL_BINDING.json'))
put('preparation/history/prior_sealed_packet.json',OLD_BINDING_TEXT)
put('preparation/adopted_source_author/COMPLETE_AUTHOR_MAP.json',text(REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json'))
put('preparation/source_repair_authority.json',{
 'source':pin(ROOT/'controls/source/RootEightPhaseFortyThreeSevenPhaseFortyTwoPreimages.lean'),
 'author_map':{'local_path':str(REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json'),**pin(REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json')},
 'author_checks':35,'independent_peer':REPAIR_PEER,
 'preservation':'Exactly one local hn10 proof fragment replaces unavailable by_contra with explicit by_cases. Five complete headers, four other bodies, four definitions, imports/options and four audits remain literal. Both branches keep the original scalar context; all full-word contracts are unchanged.',
 'failed_926395':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'position':2,'compiler_exit':1,
   'diagnostic':'Unknown by_contra tactic at56:7, as reported by Root and bound in the independent peer. No OOM or resource failure is inferred.',
   'checker_started':False,'original_endpoint':'PERMANENTLY_CLOSED'},
 'prior_cap318_complete':pin(REPAIR_DIR/'author_packet/adopted_peers/original_pair_cap318.json'),
 'current_native_status':'UNCOMPILED_NO_PERFORMANCE_CLAIM','fixed_candidate_base_unchanged':AUTHORITY_COMMIT})
put('preparation/scope_migration_checklist.json',{
 'scope':scope,'current_accepted_authority':645,'previous_authority':644,'accepted_prefix_ordinals':[645],
 'artifact':spec['artifact'],'expanded_bound':ARTIFACT_BYTES,'minimum_disk_free':MINIMUM_FREE,
 'executed_original_staged_root':MAIN_ROOT,'historical_runtime_suffix':RUNTIME_SUFFIX,
 'new_provider_work_child':NEW_PROVIDER_WORK,'new_target_work_child':NEW_TARGET_WORK,'download_basename':DOWNLOAD_NAME,
 'provider_receipt_expected':plan['providers'][0]['receipt_expected'],'native_resources_literal':plan['resources'],
 'old3_to9_records_and_sources_literal':True,'additional_research_sources':0,
 'actual_base_workflows':66,'expected_candidate_workflows':67,
 'upload_exclusion':read_json(ROOT/'preparation/upload_exclusion.json'),
 'prefix_and_crc':'UNOBSERVED_UNTIL_ROOT_AUTHORIZED_PROVIDER',
 'whole_batch_acceptance_serialization':'False remains literal; only one original accepted prefix result supplies an additional input.'})
put('preparation/AUTHOR_REPORT.json',{
 'schema':'p196-native634-static-author-report/v1','date':'2026-12-23',
 'status':'COMPLETE_STATIC_AUTHOR_CHECKS_INDEPENDENT_CONTROL_PEER_REQUIRED',
 'scope':scope,'current_authority':645,'candidate_parent':AUTHORITY_COMMIT,'candidate_parent_tree':AUTHORITY_TREE,
 'source_rule':'Only old633 target2 changes to ae1c; old633 targets3-9 and their complete records remain literal. Accepted645 is a verified byte input, never a replay target.',
 'provider_changed_lines':len(provider_delta['line_inverse']['edits']),
 'harness_changed_lines':len(execution['files']['run_new_targets.py']['edits']),
 'runtime_changed_lines':len(execution['files']['restore_runtime36.py']['edits']),
 'workflow_changed_lines':len(execution['files']['workflow.template.yml.txt']['edits']),
 'all_changed_lines_read':True,'whole_forward_inverse_exact':True,'new_upload_exclusions_added':0,
 'actual_ancestry':{
   'root_observation':pin(ROOT/'preparation/root_authority/actual_base66_workflow_inventory_raw.json'),
   'inherited_workflows':66,'expected_after_one_new634':67,'executed633_workflow_present':True,
   'executed628_workflow_absent':True,'full_inherited_trigger_review_here':False,
   'final_candidate_authentication_owner':'Root'},
 'unchanged':'Builder, installer, downloader, preflight, actions, import parser, all native limits, stop/failure rules, full original-result projection and single enclosing-ZIP upload-exclusion mechanism.',
 'adopted_full_control_authority':{
   'native633_cap_checks':2830,'complete_execution_path_findings':24,'root_static_checks':718,
   'root_actual_candidate_checks':219,'full_reports_and_exact_actual_publication_rows_read':True},
 'adopted_repair_peer':REPAIR_PEER,'checks':validation['checks'],'failed':0,
 'preparation_history':[
   'The Root publication adapter initially expected pass instead of the actual ok check field. Its failed script/error are preserved, and the corrected adapter verifies all274 actual observations.',
   'A first unexecuted harness draft accidentally changed import regex0-9 to0-8 during target-count migration. Complete line review found it after a static validator that abstracted strings. The draft and earlier PASS are preserved as incomplete coverage; the regex is now byte-identical to the predecessor and explicitly checked.',
   'The new literal-regex validator assertion had an unmatched parenthesis before execution. That validator text/error is preserved; the explicit line-equality form passes.',
   'All current whole inverses reconstruct exact executed633 bytes. No provider, tool, proof source or original intake was imported or executed.'
 ],
 'remaining_root_work':'Independent complete control peer; actual final candidate66 inherited workflows plus new634; complete trigger compatibility, fresh ref/run check, sole activation and original intake.',
 'execution':{'subject_import':0,'provider':0,'payload':0,'archive':0,'lean':0,'checker':0,'native':0,'original_endpoint':0,'ref':0}})
prefixes = {'provider':PREFIX+PROVIDER_PREFIX,'controls':PREFIX+CONTROL_PREFIX,'preparation':PREFIX+PREP_PREFIX}
def files(section, include_manifest=True):
    result = {}
    for path in sorted((ROOT/section).rglob('*')):
        if not path.is_file() or '__pycache__' in path.parts: continue
        name = path.relative_to(ROOT/section).as_posix()
        if name == 'SECTION_MANIFEST.json' and not include_manifest: continue
        result[name] = text(path)
    return result
def section_manifest(section):
    values = files(section,False)
    return {'schema':'p196-native634-section-manifest/v1','section':section,'publication_prefix':prefixes[section],'status':'INACTIVE_CURRENT_CONTROL_REVIEW_PENDING','files':[{'path':name,**pin(ROOT/section/name)} for name in values],'file_count_excluding_manifest':len(values),'bytes_excluding_manifest':sum(len(v.encode()) for v in values.values()),'native_or_ref_actions':0}
for section in ['provider','controls']: put(section+'/SECTION_MANIFEST.json',section_manifest(section))
preview = ROOT/'sparse_checkout_preview'; attached = []
for section in ['provider','controls']:
    for name,value in files(section).items():
        dest = preview/prefixes[section]/name; dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes((ROOT/section/name).read_bytes())
        require(dest.read_bytes() == (ROOT/section/name).read_bytes(), 'Exact actual sparse sibling')
        attached.append({'section':section,'publication_path':prefixes[section]+'/'+name,'local_preview_path':str(dest),**pin(dest)})
put('preparation/sparse_checkout_attachment_readback.json',{'schema':'p196-native634-actual-sparse-sibling-readback/v1','files':attached,'file_count':len(attached),'all_exact':True,'subject_execution':False})
put('preparation/SECTION_MANIFEST.json',section_manifest('preparation'))
rows = []; sections = {}
for section in ['provider','controls','preparation']:
    values = files(section); sections[section] = {'prefix':prefixes[section],'files':values}
    for name,value in values.items():
        path = ROOT/section/name
        require(value.encode() == path.read_bytes(), 'Complete text readback')
        rows.append({'section':section,'path':name,'local_path':str(path),**pin(path)})
binding = {'schema':'p196-native634-complete-local-author-binding/v1','date':'2026-12-23','status':'INACTIVE_COMPLETE_PACKET_INDEPENDENT_CONTROL_REVIEW_REQUIRED','repository':'taco-jpg/p196-algorithm','local_root':str(ROOT),
 'candidate':{'parent':AUTHORITY_COMMIT,'parent_tree':AUTHORITY_TREE,'branch':BRANCH,'workflow_path':WORKFLOW_PATH,'inherited_workflows':66,'expected_total_with_one_new_workflow':67,'ref_created':False,'final_candidate_activation_intake_owner':'Root'},
 'scope':scope,'authority':{'accepted_count':645,'publication':AUTHORITY_COMMIT,'core':pin(ROOT/'controls/core645.json')},
 'artifact':{'id':ARTIFACT_ID,'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'expanded_member_bound':ARTIFACT_BYTES,'member_count_limit':10000,'proof_member_limit':67108864},
 'provider':{'source':pin(ROOT/'provider/copy_original633_selected310.py'),'spec':pin(ROOT/'provider/copy633_spec.json'),'selection':pin(ROOT/'provider/selected310_pairs.json'),'whole_inverse':pin(ROOT/'provider/source_delta.json')},
 'controls':{name:pin(ROOT/'controls'/path) for name,path in {'harness':'run_new_targets.py','runtime':'restore_runtime36.py','workflow':'workflow.template.yml.txt','manifest':'controls_manifest.json','plan':'target_plan.json','closure':'accepted310_closure.json'}.items()},
 'validation':{'author':pin(ROOT/'preparation/author_validation.json'),'checks':validation['checks'],'failed':0,'sparse_preview_files':len(attached)},
 'source_byte_identity_frozen':True,'resource_mechanisms_unchanged':True,'git_ids_computed_not_claimed_published':True,'files':rows,'exact_file_count':len(rows),'exact_file_bytes':sum(r['bytes'] for r in rows),
 'sections':[{'section':section,'prefix':data['prefix'],'files':len(data['files']),'bytes':sum(len(v.encode()) for v in data['files'].values())} for section,data in sections.items()],
 'execution':{'provider':0,'payload':0,'archive':0,'native':0,'compiler':0,'checker':0,'original_endpoint':0,'workflow_activation':0,'ref':0}}
binding_text = js(binding); put('LOCAL_BINDING.json',binding_text)
packet = {'schema':'p196-native634-complete-provider-control-recovery-map/v1','date':'2026-12-23','repository':'taco-jpg/p196-algorithm','author':'environment_recovery','status':binding['status'],'all_file_texts_complete':True,'binding':binding,'binding_text':binding_text,'binding_identity':pin(ROOT/'LOCAL_BINDING.json'),'sections':sections,'delivery':'Complete local text map. No remote publication, workflow activation or ref action.'}
put('COMPLETE_RECOVERY_MAP.json',packet)
actual = read_json(ROOT/'COMPLETE_RECOVERY_MAP.json')
require(actual['binding_text'] == text(ROOT/'LOCAL_BINDING.json'), 'Final binding exact')
for section,data in actual['sections'].items():
    for name,value in data['files'].items(): require(value.encode() == (ROOT/section/name).read_bytes(), 'Final complete map exact')
print(js({'root':str(ROOT),'binding':pin(ROOT/'LOCAL_BINDING.json'),'map':pin(ROOT/'COMPLETE_RECOVERY_MAP.json'),'files':len(rows),'file_bytes':binding['exact_file_bytes'],'sparse_files':len(attached),'checks':validation['checks'],'scope':scope}))
