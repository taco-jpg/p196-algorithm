from pathlib import Path
import json, hashlib, shutil, re
ROOT=Path('/home/agent/uniform_four_fifteenth53_prep_0001')
INPUT=ROOT/'inputs'
OUT=ROOT/'packet'
SOURCE=Path('/workspace/scratch/f86b97150128/current-recovery/four-fifteenth-full')
def read(p): return json.loads(p.read_text())
def fp(b):
 if isinstance(b,str): b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(p,v):
 p=OUT/p;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
def body(p,s):
 p=OUT/p;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
checks=[]
def check(n,v):
 checks.append({'name':n,'passed':bool(v)})
 if not v: raise RuntimeError(n)
review=read(INPUT/'source_review/INDEPENDENT_SOURCE_REVIEW.json')
bindings=read(INPUT/'source_review/INDEPENDENT_BINDINGS.json')
for r in bindings['rows']:
 b=(SOURCE/r['path']).read_bytes()
 check('current_source/'+r['path'], all(fp(b)[k]==r[k] for k in ('bytes','sha256','git_blob_sha1','mode')))
 p=OUT/'source_current'/r['path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
for p in (INPUT/'source_review').glob('*'):
 dest=OUT/'source_current'/p.name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(p.read_bytes())
for p in (INPUT/'baseline51').glob('*'):
 dest=OUT/'baseline51'/p.name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(p.read_bytes())
pins=read(INPUT/'baseline51/gate_pins.json')
operative=read(INPUT/'baseline51/accepted_imports.json')
catalog=read(SOURCE/'authority/accepted_source_inputs51.json')
closure=read(SOURCE/'EXACT_SOURCE_CLOSURE.json')
controller=(INPUT/'baseline51/run_gate.py').read_text()
workflow=(INPUT/'baseline51/WORKFLOW.yml').read_text()
source=(SOURCE/review['source']['file']).read_text()
audit=(SOURCE/review['audit']['file']).read_text()
module,endpoint=review['module'],review['endpoint']
short=module.rsplit('.',1)[1]
check('exact_target_source',fp(source)['sha256']==review['source']['sha256'])
check('exact_target_audit',fp(audit)['sha256']==review['audit']['sha256'])
check('source_full_type',source.split('theorem '+endpoint.rsplit('.',1)[1],1)[1].split(' := by',1)[0]==review['complete_source_type'])
check('audit_full_type',audit.split('\nexample',1)[1].split(' :=',1)[0]==review['complete_literal_audit_type'])
check('source_review_current',review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']=='82be700eac045dd95701d657bbb0c2463ad88db1')
check('same_full_contract',(review['original_binders'],review['original_premises'],review['conclusion_implications'])==(17,14,5))
old_endpoint=read(INPUT/'baseline51/ENDPOINTS.json')['endpoints'][0]
target={'label':'FourteenFourFifteenth','module':module,'source_file':'source_current/'+review['source']['file'],'source_bytes':review['source']['bytes'],'source_sha256':review['source']['sha256'],'audit_file':'source_current/'+review['audit']['file'],'audit_bytes':review['audit']['bytes'],'audit_sha256':review['audit']['sha256'],'source_imports':closure['target_graph'][module],'audit_imports':[module],'endpoints':[endpoint],'audit_print_names':{endpoint:endpoint}}
write('SELECTED_TARGET.json',target)
contract={'module':module,'endpoint':endpoint,**{k:target[k] for k in ('source_file','source_bytes','source_sha256','audit_file','audit_bytes','audit_sha256')},'literal_type':review['complete_source_type'],'literal_type_sha256':fp(review['complete_source_type'])['sha256'],'full_declaration':'theorem '+endpoint.rsplit('.',1)[1]+review['complete_source_type'],'audit_literal_type':review['complete_literal_audit_type'],'audit_literal_type_sha256':fp(review['complete_literal_audit_type'])['sha256'],'public_telescope':review['public_telescope'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'retained_entire_pruning_conclusion':True,'native_acceptance':None,'literal_support':old_endpoint['literal_support'],'tuple_coordinates':old_endpoint['tuple_coordinates']}
write('CURRENT_ENDPOINT_CONTRACT.json',contract)
authority={'review_commit':'88779732c1e0cfe8334961c7ffa4f8dec2fcc33a','candidate_commit':review['candidate']['commit'],'file':'source_current/INDEPENDENT_SOURCE_REVIEW.json',**fp((INPUT/'source_review/INDEPENDENT_SOURCE_REVIEW.json').read_bytes()),'bindings_file':'source_current/INDEPENDENT_BINDINGS.json','bindings':fp((INPUT/'source_review/INDEPENDENT_BINDINGS.json').read_bytes()),'exact_source_scope':{'new_modules':1,'endpoints':1},'type_fields':['complete_source_type','complete_literal_audit_type','public_telescope'],'source_file':target['source_file'],'audit_file':target['audit_file'],'static_check_count':963,'current_source_bodies':34,'total_genuine_review_packet_files':42,'this_preparation_retains_source34_plus_two_operative_review_bodies':36}
write('SOURCE_AUTHORITY.json',authority)
check('51_operative_rows',len(operative['imports'])==len(catalog['imports'])==51)
cm={x['module']:x for x in catalog['imports']}
different=[]
for row in operative['imports']:
 other=cm[row['module']]
 check('same51_imports/'+row['module'],row['imports']==other['imports'])
 for role in ('source','object'):
  a,b=row[role],other[role]
  check('same51_product/'+row['module']+'/'+role, all(a[k]==b[k] for k in ('bytes','sha256')))
 if row!=other: different.append(row['module'])
check('only_third_catalog_schema_difference',different==['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn'])
third=operative['imports'][-1];cthird=cm[third['module']]
comparison={'schema':1,'status':'VERIFIED_OPERATIVE51_SELECTED_WITHOUT_REWRITING_SOURCE_CATALOG','operative_manifest':{'file':'baseline51/accepted_imports.json',**fp((INPUT/'baseline51/accepted_imports.json').read_bytes()),'schema':operative['schema'],'count':51},'source_catalog':{'file':'source_current/authority/accepted_source_inputs51.json',**fp((SOURCE/'authority/accepted_source_inputs51.json').read_bytes()),'schema':catalog['schema'],'not_a_runtime_restoration_manifest':True},'exact_same_records':50,'different_record_modules':different,'third_products':{k:{'catalog':cthird[k],'operative':third[k]} for k in ('source','object')},'qualification':'The same Third source/object immutable locators use git_blob_sha1 in the descriptive catalog and git_blob plus original_mode in the reviewed resolver record. Preserve the full operative51 records, providers, contexts and all unknown/null fields; append actual Fourth/Pruning authority only after genuine admission.','new_records':None,'accepted_now':51,'intended_later':53}
write('OPERATIVE51_INTERFACE.json',comparison)
pending=[]
for m,imports in closure['pending_graph'].items():
 pending.append({'module':m,'imports':imports,'actual_original_admission':None,'actual_original_source_provider':None,'actual_original_object_provider':None,'actual_original_audit_provider':None,'status':'PENDING_ROOT_ORIGINAL_NATIVE_ADMISSION'})
write('PENDING_ADMISSIONS.json',{'schema':1,'status':'UNFINALIZED_TWO_ADMISSIONS_AND_NATIVE_CLAIM_PENDING','accepted_now':51,'pending':pending,'intended_accepted_after':53,'native_task_claim':None,'source_only_target':module,'new_modules':1,'endpoints':1,'prospective_native_stages':3,'not_a_dependency':'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport','native_ready':False})
graph=closure['graph']
check('intended_closure54',len(graph)==54)
check('no_fifth_dependency',not any('FourteenFifthColumnSupport' in n for n in graph))
check('project_edges90',sum(d.startswith('P196.') for ds in graph.values() for d in ds)==90)
check('std_edges5',sum(d=='Std' for ds in graph.values() for d in ds)==5)
write('INTENDED_SOURCE_CLOSURE.json',{'schema':1,'status':'SOURCE_GRAPH_ONLY_ADMISSION_PENDING','accepted_now_graph':closure['accepted_graph'],'pending_admission_graph':closure['pending_graph'],'intended_future_accepted_graph':{**closure['accepted_graph'],**closure['pending_graph']},'target_graph':closure['target_graph'],'graph':graph,'accepted_now':51,'pending_admissions':2,'intended_accepted_after':53,'new_modules':1,'endpoints':1,'native_stages_if_later_reviewed_and_activated':3,'total_nodes':54,'project_edges':90,'standard_edges':5,'actual_53_admission':None,'historical_source_scope_unchanged':True})
start=controller.index('        def stage(target, stage_name, command, new_object=None):')
end=controller.index('        need(len(record["targets"])',start)
native=controller[start:end]
check('native3921',len(native.encode())==3921 and fp(native)['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
write('PRESERVED_NATIVE_UNIT.json',{'schema':1,'status':'EXACT_EXISTING_NATIVE_ROUTINE_FOR_REUSE','baseline':'baseline51/run_gate.py','start_marker':'        def stage(target, stage_name, command, new_object=None):','end_marker':'        need(len(record["targets"])','identity':fp(native),'limits':pins['limits'],'runtime':pins['runtime'],'old_proof_processes':0})
groups=[]
draft=workflow
def replace(label,b,a):
 global draft
 count=draft.count(b)
 check('workflow_match/'+label,count>0)
 draft=draft.replace(b,a)
 groups.append({'label':label,'before':b,'after':a,'occurrences':count})
replace('route_and_evidence_names','fourteen-fourth-pruning-fifth','fourteen-four-fifteenth')
replace('bootstrap_count_label','exact fifty-one-input bootstrap','exact fifty-three-input bootstrap')
replace('scope_label','Disabled or mismatched Fourth-Pruning-Fifth same-history gate','Disabled or mismatched FourteenFourFifteenth same-history gate')
replace('archived51_code_paths',"('run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original50/run_gate.py')","('run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original51/run_gate.py','original51/original50/run_gate.py')")
replace('single_target_stage_label','"Verify Fourth then Pruning then Fifth: three new modules and three complete endpoints"','"Verify FourteenFourFifteenth: one new module and one complete endpoint"')
allowed=next(x for x in draft.splitlines() if 'allowed_objects=' in x)
obj='r64-fourteen-four-fifteenth-native/objects/'+module.replace('.','/')+'.olean'
replace('single_new_object_export',allowed,'           allowed_objects={'+json.dumps(obj)+'}')
a=draft.index('           text_targets={');b=draft.index('\n           try:',a)
prefix='r64-fourteen-four-fifteenth-native/'
projection={'r64-fourteen-four-fifteenth-bootstrap.log':None,obj:None,prefix+'lean/'+module.replace('.','/')+'.lean':{'bytes':target['source_bytes'],'sha256':target['source_sha256']},prefix+'lean/Audits/'+short+'.lean':{'bytes':target['audit_bytes'],'sha256':target['audit_sha256']},prefix+'evidence/'+short+'.compile.log':None,prefix+'evidence/'+short+'.official_replay.log':None,prefix+'evidence/'+short+'.imported_audit.log':None,prefix+'evidence/run.json':None,'r64-fourteen-four-fifteenth-native-export-manifest.json':None}
replacement='           text_targets={\n'+''.join('               '+json.dumps(k)+':'+('None' if v is None else json.dumps(v,separators=(',',':')))+',\n' for k,v in projection.items())+'           }'
replace('single_target_projection',draft[a:b],replacement)
inverse=draft
for g in reversed(groups):
 check('workflow_inverse_occurrences/'+g['label'],inverse.count(g['after'])==g['occurrences'])
 inverse=inverse.replace(g['after'],g['before'])
check('whole_workflow_inverse',inverse==workflow)
check('outer150_unchanged','    timeout-minutes: 150\n' in draft)
body('draft/WORKFLOW.yml.txt',draft)
write('DRAFT_WORKFLOW_DELTA.json',{'schema':1,'status':'UNFINALIZED_DATA_TEMPLATE_NOT_ACTIVE_WORKFLOW','before':fp(workflow),'after':fp(draft),'groups':groups,'whole_inverse_exact':True,'missing_native_admissions':2,'claim':None,'activation':False})
write('PREPARATION_STATUS.json',{'schema':1,'status':'UNFINALIZED_AUTHOR_WORK_PRODUCT_NOT_NATIVE_READY','source_candidate':'82be700eac045dd95701d657bbb0c2463ad88db1','genuine_source_review':'88779732c1e0cfe8334961c7ffa4f8dec2fcc33a','baseline_disabled_author_gate':'7649e7468c3899cb787968d7bfd46286de097e38','genuine_baseline_control_review':'9ceb777d961619b373debf10828228f57acb8b6d','existing_accepted_inputs':51,'pending_original_admissions':pending,'intended_scope':{'accepted_inputs':53,'new_modules':1,'new_endpoints':1,'native_stages':3},'actual_native_claim':None,'current_control_review':None,'enabled':False,'native_ready':False,'root_only_activation_and_original_intake':True,'Fifth_dependency':False,'runtime_reset':'Earlier unpersisted DATA work was lost. This work product is reconstructed only from authenticated saved immutable bodies and the retained local34-body source packet. No native or original action occurred during replacement.','execution':{'project_controller':0,'helper':0,'AST':0,'Lean':0,'replay':0,'model':0,'provider':0,'original_endpoint':0,'ref':0}})
write('PREPARATION_DATA_CHECKS.json',{'schema':1,'status':'PASS_DATA_PREPARATION_ONLY','check_count':len(checks),'failed':0,'checks':checks,'native_ready':False,'model_or_project_execution':0})
rows=[]
for p in sorted(OUT.rglob('*')):
 if p.is_file(): rows.append({'path':p.relative_to(OUT).as_posix(),**fp(p.read_bytes())})
write('PREPARATION_MANIFEST.json',{'schema':1,'status':'UNFINALIZED_PREPARATION_BODY_BINDINGS','self_excluded':True,'rows':rows})
print(json.dumps({'status':'PASS','checks':len(checks),'files_without_manifest':len(rows),'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'native':fp(native),'workflow_groups':len(groups),'path':str(OUT)}))
