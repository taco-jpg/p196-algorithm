"""Seal full local native629 text/metadata; no remote or native action."""
from common import *
validation=read_json(ROOT/'preparation/author_validation.json')
require(validation['status']=='PASS' and validation['failed']==0 and REPAIR_PEER is not None,'Complete repair peer and author validation required')
plan=read_json(ROOT/'controls/target_plan.json')
spec=read_json(ROOT/'provider/copy628_spec.json')
execution=read_json(ROOT/'preparation/execution_delta.json')
provider_delta=read_json(ROOT/'provider/source_delta.json')
def pin(p):
 value=identity(p.read_bytes())
 return {'bytes':value['bytes'],'sha256':value['sha256'],'computed_git_blob':value['git_blob']}
scope={'targets':25,'audits':105,'accepted_pairs':293,'source_bytes':sum(t['source_bytes'] for t in TARGETS),'selected_source_object_files':586,'selected_pair_bytes':PAIR_BYTES,'selected_bodies_with_runtime':587,'selected_bytes_with_runtime':TOTAL_BYTES}
put('preparation/history/failed_f6f.lean',text(OLD/'controls/source/RootEightPhaseFortyThreeThreeTripleSources.lean'))
put('preparation/history/triple_sources_five_edit_delta.json',text(BASE/'triple_sources_repairf6/proof_delta.json'))
put('preparation/history/triple_sources_author_binding.json',text(BASE/'triple_sources_repairf6/author_packet/LOCAL_BINDING.json'))
put('preparation/source_repair_authority.json',{
 'source':pin(ROOT/'controls/source/RootEightPhaseFortyThreeThreeTripleSources.lean'),
 'author_map':{'local_path':str(BASE/'triple_sources_repairf6/COMPLETE_AUTHOR_MAP.json'),**pin(BASE/'triple_sources_repairf6/COMPLETE_AUTHOR_MAP.json')},
 'author_checks':81,'independent_peer':REPAIR_PEER,
 'preservation':'Five exact proof edits in two private bodies. Seven full headers, three predicates, five other bodies, both audits, actual maps and complete physical parents are literal.',
 'failed_f6f':{'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'position':2,'compiler_exit':1,'omega_failures':18,'checker_started':False,'original_log':'PERMANENTLY_CLOSED'},
 'current_native_status':'UNCOMPILED_NO_PERFORMANCE_CLAIM'})
put('preparation/scope_migration_checklist.json',{
 'scope':scope,'current_accepted_authority':628,'previous_authority':627,'accepted_prefix_ordinals':[628],
 'artifact':spec['artifact'],'expanded_bound':ARTIFACT_BYTES,'minimum_disk_free':SCOPE['minimum_disk_free'],
 'executed_original_staged_root':MAIN_ROOT,'historical_runtime_suffix':RUNTIME_SUFFIX,
 'new_provider_work_child':NEW_PROVIDER_WORK,'new_target_work_child':NEW_TARGET_WORK,'download_basename':DOWNLOAD_NAME,
 'provider_receipt_expected':plan['providers'][0]['receipt_expected'],'native_resources_literal':plan['resources'],
 'old3_to26_records_and_sources_literal':True,'additional_research_source_count':0,
 'upload_exclusion':read_json(ROOT/'preparation/upload_exclusion.json'),
 'prefix_and_crc':'UNOBSERVED_UNTIL_ROOT_AUTHORIZED_PROVIDER'})
put('preparation/AUTHOR_REPORT.json',{
 'schema':'p196-native629-static-author-report/v1','date':'2026-12-23',
 'status':'COMPLETE_STATIC_AUTHOR_CHECKS_INDEPENDENT_CONTROL_PEER_REQUIRED',
 'scope':scope,'current_authority':628,'candidate_parent':AUTHORITY_COMMIT,
 'source_rule':'Only old628 target2 changes to2bd5. Old628 targets3-26 and their complete target records remain literal.',
 'provider_changed_lines':len(provider_delta['line_inverse']['edits']),
 'harness_changed_lines':len(execution['files']['run_new_targets.py']['edits']),
 'runtime_changed_lines':len(execution['files']['restore_runtime36.py']['edits']),
 'workflow_changed_lines':len(execution['files']['workflow.template.yml.txt']['edits']),
 'all_whole_forward_inverses_exact':True,'new_upload_exclusions_added':0,
 'ancestry_correction':{'record':pin(ROOT/'preparation/ancestry_correction.json'),'actual_base_inherited_workflows':61,'expected_total_after_one_new629':62,'old62_draft_preserved':True,'provider_harness_runtime_plan_literal':True},
 'unchanged':'Builder, installer, downloader, preflight, action pins, native resources, stop/failure rules, single upload exclusion mechanism and full original-result projection.',
 'adopted_full_control_peer':{'native628_cap_checks':2292,'complete_execution_path_findings':24},
 'adopted_source_repair_peer':REPAIR_PEER,'checks':validation['checks'],'failed':0,
 'remaining_root_work':'Independent control delta review; authenticate final actual candidate,61 inherited workflow identities plus one new629 workflow, and branch exclusions; sole activation and original intake.',
 'execution':{'subject_import':0,'provider':0,'payload':0,'archive':0,'lean':0,'checker':0,'native':0,'original_log':0,'ref':0}})
prefixes={'provider':PREFIX+PROVIDER_PREFIX,'controls':PREFIX+CONTROL_PREFIX,'preparation':PREFIX+PREP_PREFIX}
def files(section,include_manifest=True):
 out={}
 for p in sorted((ROOT/section).rglob('*')):
  if not p.is_file() or '__pycache__' in p.parts: continue
  name=p.relative_to(ROOT/section).as_posix()
  if name=='SECTION_MANIFEST.json' and not include_manifest: continue
  out[name]=text(p)
 return out
def manifest(section):
 values=files(section,False)
 return {'schema':'p196-native629-section-manifest/v1','section':section,'publication_prefix':prefixes[section],'status':'INACTIVE_CURRENT_CONTROL_REVIEW_PENDING','files':[{'path':n,**pin(ROOT/section/n)} for n in values],'file_count_excluding_manifest':len(values),'bytes_excluding_manifest':sum(len(v.encode()) for v in values.values()),'native_or_ref_actions':0}
for section in ['provider','controls']: put(section+'/SECTION_MANIFEST.json',manifest(section))
preview=ROOT/'sparse_checkout_preview'; attached=[]
for section in ['provider','controls']:
 for name,value in files(section).items():
  dest=preview/prefixes[section]/name; dest.parent.mkdir(parents=True,exist_ok=True)
  dest.write_bytes((ROOT/section/name).read_bytes())
  require(dest.read_bytes()==(ROOT/section/name).read_bytes(),'Sparse sibling exact')
  attached.append({'section':section,'publication_path':prefixes[section]+'/'+name,'local_preview_path':str(dest),**pin(dest)})
put('preparation/sparse_checkout_attachment_readback.json',{'schema':'p196-native629-actual-sparse-sibling-readback/v1','files':attached,'file_count':len(attached),'all_exact':True,'subject_execution':False})
put('preparation/SECTION_MANIFEST.json',manifest('preparation'))
rows=[]; sections={}
for section in ['provider','controls','preparation']:
 values=files(section); sections[section]={'prefix':prefixes[section],'files':values}
 for name,value in values.items():
  p=ROOT/section/name; require(value.encode()==p.read_bytes(),'Complete text readback')
  rows.append({'section':section,'path':name,'local_path':str(p),**pin(p)})
binding={'schema':'p196-native629-complete-local-author-binding/v1','date':'2026-12-23','status':'INACTIVE_COMPLETE_PACKET_INDEPENDENT_CONTROL_REVIEW_REQUIRED','repository':'taco-jpg/p196-algorithm','local_root':str(ROOT),
 'candidate':{'parent':AUTHORITY_COMMIT,'branch':BRANCH,'inherited_workflows':61,'expected_total_with_one_new_workflow':62,'ref_created':False,'final_candidate_activation_intake_owner':'Root'},
 'scope':scope,'authority':{'accepted_count':628,'publication':AUTHORITY_COMMIT,'core':pin(ROOT/'controls/core628.json')},
 'artifact':{'id':ARTIFACT_ID,'run':ORIGINAL_RUN,'job':ORIGINAL_JOB,'bytes':ARTIFACT_BYTES,'sha256':ARTIFACT_SHA,'expanded_member_bound':ARTIFACT_BYTES,'member_count_limit':10000,'proof_member_limit':67108864},
 'provider':{'source':pin(ROOT/'provider/copy_original628_selected293.py'),'spec':pin(ROOT/'provider/copy628_spec.json'),'selection':pin(ROOT/'provider/selected293_pairs.json'),'whole_inverse':pin(ROOT/'provider/source_delta.json')},
 'controls':{n:pin(ROOT/'controls'/p) for n,p in {'harness':'run_new_targets.py','runtime':'restore_runtime36.py','workflow':'workflow.template.yml.txt','manifest':'controls_manifest.json','plan':'target_plan.json','closure':'accepted293_closure.json'}.items()},
 'validation':{'author':pin(ROOT/'preparation/author_validation.json'),'checks':validation['checks'],'failed':0,'sparse_preview_files':len(attached)},
 'source_byte_identity_frozen':True,'resource_mechanisms_unchanged':True,'git_ids_computed_not_claimed_published':True,
 'ancestry_correction':pin(ROOT/'preparation/ancestry_correction.json'),
 'files':rows,'exact_file_count':len(rows),'exact_file_bytes':sum(r['bytes'] for r in rows),
 'sections':[{'section':s,'prefix':prefixes[s],'files':len(d['files']),'bytes':sum(len(v.encode()) for v in d['files'].values())} for s,d in sections.items()],
 'execution':{'provider':0,'payload':0,'archive':0,'native':0,'compiler':0,'checker':0,'original_log':0,'workflow_activation':0,'ref':0}}
binding_text=js(binding); put('LOCAL_BINDING.json',binding_text)
packet={'schema':'p196-native629-complete-provider-control-recovery-map/v1','date':'2026-12-23','repository':'taco-jpg/p196-algorithm','author':'environment_recovery','status':binding['status'],'all_file_texts_complete':True,'binding':binding,'binding_text':binding_text,'binding_identity':pin(ROOT/'LOCAL_BINDING.json'),'sections':sections,'delivery':'Complete local text map. No remote publication, workflow activation or ref action.'}
put('COMPLETE_RECOVERY_MAP.json',packet)
actual=read_json(ROOT/'COMPLETE_RECOVERY_MAP.json')
require(actual['binding_text']==text(ROOT/'LOCAL_BINDING.json'),'Final binding readback')
for section,data in actual['sections'].items():
 for name,value in data['files'].items(): require(value.encode()==(ROOT/section/name).read_bytes(),'Final complete map readback')
print(js({'root':str(ROOT),'binding':pin(ROOT/'LOCAL_BINDING.json'),'map':pin(ROOT/'COMPLETE_RECOVERY_MAP.json'),'files':len(rows),'file_bytes':binding['exact_file_bytes'],'sparse_files':len(attached),'checks':validation['checks'],'scope':scope}))
