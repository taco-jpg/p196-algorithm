from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,re,shutil
R=Path(__file__).resolve().parent;PK=R/'packet'
OLD=Path('/workspace/scratch/uniform-lower-long-exit-native-preparation172')
CHECKED=Path('/workspace/scratch/uniform-lower-long-exit-checked173')
SOURCE=Path('/workspace/scratch/uniform-lower-long-exit-ancestor-filter-0001')
REVIEW=Path('/workspace/scratch/cap-lower-long-exit-ancestor-filter-independent-review-0001')
CLAIM_SOURCE=Path('/workspace/scratch/root468-long-exit-controls173/ROOT_LONG_EXIT_GRANT.json')
SOURCE_COMMIT='a09232d5f98a9f3ec971481a1be2bdb08615abf1'
SOURCE_READBACK='cba2ece5ef554346bfdfbadf1449ccb343e09447'
SOURCE_ROOT='research/checkpoints/f86-lower-long-exit-ancestor-filter-source170'
REVIEW_COMMIT='af9a9eee395311df027d715a509e2a1a905149d9'
REVIEW_READBACK='e05cc648ee574b6919738bb9fb8ce1d31c9f3ef1'
REVIEW_ROOT='research/checkpoints/f86-lower-long-exit-ancestor-filter-independent-source-review171'
CHECKED_COMMIT='5416e7eb5bd56f098f37f338856b97f4d8f01563'
CHECKED_READBACK='4d8be5a783565a250c46c334739a8f6e54e982fd'
MODULE='LowerLongExitAncestorFilter';PARENT='LowerLongExitCarryPorts'
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def put(name,value):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n')
def transfer(path,name):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,p);assert p.read_bytes()==Path(path).read_bytes()
def link(path,new):
 path=Path(path);new=Path(new);new.parent.mkdir(parents=True,exist_ok=True)
 if not new.exists():os.link(path,new)
 assert (path.stat().st_dev,path.stat().st_ino)==(new.stat().st_dev,new.stat().st_ino)

source_publication=json.loads((SOURCE/'PUBLICATION_COMPLETE.json').read_text())
assert source_publication['candidate']['commit']==SOURCE_COMMIT and source_publication['candidate']['root']==SOURCE_ROOT
assert source_publication['readback']['commit']==SOURCE_READBACK and source_publication['readback']['root']==SOURCE_ROOT+'-readback'
review_publication=json.loads((REVIEW/'PUBLICATION_COMPLETE.json').read_text())
assert review_publication['review']['commit']==REVIEW_COMMIT and review_publication['review']['root']==REVIEW_ROOT
assert review_publication['readback']['commit']==REVIEW_READBACK and review_publication['readback']['root']==REVIEW_ROOT+'-readback'
checked_publication=json.loads((CHECKED/'PUBLICATION_COMPLETE.json').read_text())
assert checked_publication['candidate']['commit']==CHECKED_COMMIT and checked_publication['readback']['commit']==CHECKED_READBACK
snapshot=json.loads(CLAIM_SOURCE.read_text())['task']
assert snapshot['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports' and snapshot['agentNumber']==468 and snapshot['fence']==1
put('ACTUAL_NATIVE_CLAIM.json',{'task':snapshot})
put('CLAIM_SNAPSHOT_BINDING.json',{'schema':1,'source_path':str(CLAIM_SOURCE),'source_binding':pin(CLAIM_SOURCE),'selected_field':'task','exact_selected_value':snapshot,
 'qualification':'Historical issuance snapshot of the same Root-owned task and fence only. Its LongExit grant was consumed by closed35323. It gives no authority for this disabled AncestorFilter preparation; a fresh current Root grant and complete enabled readback are required.'})
baseline=json.loads((OLD/'INPUT_BINDINGS.json').read_text());inputs=copy.deepcopy(baseline);restored=[]
for x in inputs['objects']:
 old=Path(x['path']);new=R/'objects'/x['relative_path'];link(old,new)
 assert new.stat().st_size==x['binding']['bytes'] and new.stat().st_mode&0o777==x['permissions']
 x['path']=str(new);x['restoration_source']=str(old)
 restored.append({'module':x['module'],'path':str(new),'source':str(old),'binding':x['binding'],'same_device_inode':True})
closed=json.loads((OLD/'LEAN_VERIFICATION.json').read_text())
assert closed['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(closed['stages'])==3
parent_object=OLD/'objects'/(PARENT+'.olean');parent_pin=pin(parent_object)
assert parent_pin==closed['components'][PARENT]['object']==closed['generated_objects'][PARENT]
assert parent_pin['bytes']==2581840 and parent_pin['sha256']=='63d806928044cc290325b1b3e019023aef8f003cf0b1d440b4c8801fe3b38133'
link(parent_object,R/'objects'/(PARENT+'.olean'))
inputs['objects'].append({'module':PARENT,'relative_path':PARENT+'.olean','path':str(R/'objects'/(PARENT+'.olean')),
 'restoration_source':str(parent_object),'historical_original_path':str(parent_object),'binding':parent_pin,
 'permissions':parent_object.stat().st_mode&0o777,'method':'exact_checked_component_hardlink','accepted_component_commit':CHECKED_COMMIT,'accepted_component_readback':CHECKED_READBACK})
restored.append({'module':PARENT,'path':str(R/'objects'/(PARENT+'.olean')),'source':str(parent_object),'binding':parent_pin,'same_device_inode':True})
source_path=SOURCE/'packet'/(MODULE+'.lean');audit_path=SOURCE/'packet'/(MODULE+'Audit.lean')
metadata=json.loads((SOURCE/'packet/SOURCE_CONSTRUCTION.json').read_text())
assert pin(source_path)==metadata['source'] and pin(audit_path)==metadata['audit']
source_text=source_path.read_text();audit_text=audit_path.read_text()
source_queries=['P196.Research.'+MODULE+'.'+x for x in re.findall(r'^#print axioms (.+)$',source_text,re.M)]
audit_queries=re.findall(r'^#print axioms (.+)$',audit_text,re.M)
names=['same_matched_lower_high_triple_impossible','same_eight_lower_high_exit_next_ports','same_four_lower_exit_next_ports','same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter']
assert source_queries==['P196.Research.'+MODULE+'.'+x for x in names]
assert audit_queries==['literal_'+x for x in names]
transfer(source_path,'source/'+MODULE+'.lean');transfer(audit_path,'source/'+MODULE+'Audit.lean')
inputs['sources']={k:{'path':str(R/'source'/p.name),'relative_path':p.name,'binding':pin(p),'permissions':p.stat().st_mode&0o777,'immutable_candidate_path':p.name} for k,p in [('consumer_source',source_path),('consumer_audit',audit_path)]}
inputs['targets']=[{'module':MODULE,'source_key':'consumer_source','audit_key':'consumer_audit','query_namespace':'P196.Research.'+MODULE+'.','imports':[PARENT],'source_queries':source_queries,'audit_queries':audit_queries}]
inputs.update(status='DISABLED_ANCESTOR_FILTER_FIRST_THREE_STAGE_ATTEMPT',source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,
 source_root=SOURCE_ROOT,source_readback_root=SOURCE_ROOT+'-readback',object_count=65,explicit_imports={MODULE:[PARENT]},explicit_project_imports={MODULE:[PARENT]},
 accepted_long_exit_component={'commit':CHECKED_COMMIT,'readback':CHECKED_READBACK,'module':PARENT,'object':parent_pin,'repeat_stages_allowed':0})
inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
put('INPUT_BINDINGS.json',inputs)
put('INPUT_RESTORATION.json',{'schema':1,'objects':restored,'exact65_hardlinks':True,'runtime_map_changed':False,'new_long_exit_object_stream_hash_verified':True,
 'prior64_content_rehashes_in_preparation':0,'qualification':'Exact same physical accepted input inodes. All65 byte and permission checks remain mandatory before and after each new stage.'})
back=copy.deepcopy(inputs)
for k in ['status','source_commit','source_readback','source_root','source_readback_root','object_count','targets','sources','explicit_imports','explicit_project_imports']:back[k]=copy.deepcopy(baseline[k])
back.pop('accepted_long_exit_component');back['objects'].pop()
for x,old in zip(back['objects'],baseline['objects']):x['path']=old['path'];x['restoration_source']=old['restoration_source']
back['search_path']['LEAN_PATH']=baseline['search_path']['LEAN_PATH'];assert back==baseline
put('INPUT_MAP_EXACT_DELTA.json',{'schema':1,'baseline':pin(OLD/'INPUT_BINDINGS.json'),'current':pin(R/'INPUT_BINDINGS.json'),'whole_structural_inverse_exact':True,
 'changes':['exact current AncestorFilter source/root/readback and complete source/audit','one target with all4+4 query names','64 input paths/restoration pointers','append exact checked LongExit','count65','owned LEAN_PATH','accepted LongExit receipt'],
 'inherited64_order_bindings_modes_exact':True,'complete_runtime1476_exact':True,'prior_checked_carrier_and_first_exit_records_unchanged_except_paths':True})
reuse={'schema':1,'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','outcome_commit':CHECKED_COMMIT,'outcome_readback':CHECKED_READBACK,'module':PARENT,
 'source_commit':closed['source_commit'],'source_readback':closed['source_readback'],'object':parent_pin,'saved_report':pin(OLD/'LEAN_VERIFICATION.json'),
 'stages':closed['stages'],'same_object_for_all_stages':True,'repeat_stages_allowed':0,'canonical_global_pool_admission':False}
put('CHECKED_LONG_EXIT_REUSE.json',reuse)
for n in ['CHECKED_CARRIER_REUSE.json','CHECKED_FIRST_EXIT_REUSE.json']:transfer(OLD/n,n)
h=copy.deepcopy(json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text()));h['historical_previous_scope']=h['scope']
h['scope']='Lower carry-ports history; first AncestorFilter compile, official replay and full literal audit, reusing all accepted parents.'
h['prior_native_attempts']+=1;h['prior_full_history_lower_bound_seconds']=closed['full_history_cost_lower_bound_seconds'];h['prior_comparable_native_seconds']=closed['comparable_native_history_seconds']
h['last_checked_long_exit']={'commit':CHECKED_COMMIT,'readback':CHECKED_READBACK,'session':35323,'status':closed['status'],'report_binding':pin(OLD/'LEAN_VERIFICATION.json'),
 'full_wrapper_seconds':closed['current_full_wrapper_seconds'],'comparable_native_seconds':closed['current_comparable_native_seconds'],'object':parent_pin,'native_processes_started':3,'accepted_parent_stages_repeated':0}
put('PRIOR_ATTEMPT_HISTORY.json',h)

old_text=(OLD/'verify_three_stages.py').read_text();text=old_text;operations=[]
def replace(a,b,label):
 global text
 assert text.count(a)==1,label
 text=text.replace(a,b,1);operations.append({'label':label,'old':a,'new':b,'count':1})
replace("len(inputs['objects'])==64","len(inputs['objects'])==65",'one checked LongExit input')
replace("'input_objects':64","'input_objects':65",'current static report count')
for a,b,label in [('45950fe70eb410ec288389a95c8fab237c1804ee',SOURCE_COMMIT,'current AncestorFilter source'),('64b5f2fed84dd6269cebc75d63ca2caa4d4a0416',SOURCE_READBACK,'current source readback'),
 ('research/checkpoints/f86-lower-long-exit-carry-ports-source',SOURCE_ROOT,'current actual source root'),('e7adf054bdf21f5a6ba7285b5727558cce45eb62',REVIEW_COMMIT,'current genuine source review'),('cc133b15d11b635e342c64d6d0b560ed92ebb78d',REVIEW_READBACK,'current genuine review readback')]:replace(a,b,label)
replace("assert source_review['candidate']==inputs['source_commit'] and source_review['readback']==inputs['source_readback']\nassert source_review['source_changes_requested']==0 and source_review['compiled'] is False",
 "assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']\nassert source_review['author_readback']['commit']==inputs['source_readback'] and source_review['author_readback']['root']==inputs['source_readback_root']\nassert source_review['source_changes_requested']==[] and source_review['compiled'] is False\nassert source_review['current_public_arities']==[31,30,32,51] and source_review['additional_public_premises']==[]",'actual complete Cap source-review schema')
replace("('checked_first_exit_reuse','CHECKED_FIRST_EXIT_REUSE.json')","('checked_first_exit_reuse','CHECKED_FIRST_EXIT_REUSE.json'),('checked_long_exit_reuse','CHECKED_LONG_EXIT_REUSE.json')",'all three checked parent publication receipts')
replace("assert [x['module'] for x in targets]==['LowerLongExitCarryPorts']\nassert inputs['explicit_imports']=={'LowerLongExitCarryPorts':['LowerFirstExitCarryPorts']}",
 "assert [x['module'] for x in targets]==['LowerLongExitAncestorFilter']\nassert inputs['explicit_imports']=={'LowerLongExitAncestorFilter':['LowerLongExitCarryPorts']}",'only current target and exact import')
replace("Decimal('670.06375538599588')","Decimal('763.23987527099588')",'current lower full-history763')
replace("Decimal('450.45655887499588')","Decimal('509.04536259299588')",'current comparable native509')
replace("assert 'LowerLongExitCarryPorts' not in {x['module'] for x in inputs['objects']}","assert 'LowerLongExitAncestorFilter' not in {x['module'] for x in inputs['objects']}",'new target absent from inputs')
replace("assert history['last_checked_first_exit']['object']==first_exit[0]['binding']\n",
"""assert history['last_checked_first_exit']['object']==first_exit[0]['binding']
long_exit=[x for x in inputs['objects'] if x['module']=='LowerLongExitCarryPorts']
assert len(long_exit)==1
long_exit_reuse=json.loads((root/'CHECKED_LONG_EXIT_REUSE.json').read_text())
assert long_exit_reuse['outcome_commit']=='5416e7eb5bd56f098f37f338856b97f4d8f01563'
assert long_exit_reuse['outcome_readback']=='4d8be5a783565a250c46c334739a8f6e54e982fd'
assert long_exit_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and long_exit_reuse['repeat_stages_allowed']==0
assert long_exit_reuse['object']==long_exit[0]['binding']==inputs['accepted_long_exit_component']['object']
assert long_exit[0]['binding']=={'bytes':2581840,'sha256':'63d806928044cc290325b1b3e019023aef8f003cf0b1d440b4c8801fe3b38133','git_blob_sha1':'e293cc906d69467184737db6162d1386e9e65fa0','mode':'100644'}
assert [x['stage'] for x in long_exit_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==long_exit[0]['binding'] for x in long_exit_reuse['stages'])
assert history['last_checked_long_exit']['commit']==long_exit_reuse['outcome_commit']
assert history['last_checked_long_exit']['object']==long_exit[0]['binding']
""",'preserve prior guards and append exact accepted LongExit stages')
inverse=text
for op in reversed(operations):
 assert inverse.count(op['new'])==1,op['label'];inverse=inverse.replace(op['new'],op['old'],1)
assert inverse==old_text;ast.parse(text)
assert text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):]
(R/'verify_three_stages.py').write_text(text)
put('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline_path':str(OLD/'verify_three_stages.py'),'baseline':pin(OLD/'verify_three_stages.py'),'current':pin(R/'verify_three_stages.py'),
 'operations':operations,'whole_inverse_exact':True,'execution_resource_cleanup_postcheck_log_accounting_engine_exact':True,'native_calls':0})
transfer(REVIEW/'packet/INDEPENDENT_SOURCE_REVIEW.json','SOURCE_REVIEW.json');review=json.loads((R/'SOURCE_REVIEW.json').read_text())
assert review['candidate']==source_publication['candidate'] and review['author_readback']['commit']==SOURCE_READBACK
for field,path in [('source',source_path),('audit',audit_path)]:assert {k:v for k,v in review[field].items() if k!='file'}==pin(path)
put('SOURCE_REVIEW_BINDING.json',{'schema':1,'commit':REVIEW_COMMIT,'root':REVIEW_ROOT,'readback_commit':REVIEW_READBACK,'readback_root':REVIEW_ROOT+'-readback',
 'main':pin(REVIEW/'packet/INDEPENDENT_SOURCE_REVIEW.json'),'readback':pin(REVIEW/'readback/SOURCE_READBACK.json'),
 'source_approval_status':review['status'],'control_review_pending':True,'native_authority_pending':True})
for name,path in {
 'BASELINE_THREE_STAGE_RUNNER.py':OLD/'verify_three_stages.py','CHECKED_LONG_EXIT_REPORT.json':OLD/'LEAN_VERIFICATION.json',
 'CHECKED_LONG_EXIT_READBACK.json':CHECKED/'readback/SOURCE_READBACK.json','CHECKED_LONG_EXIT_SCOPE.json':CHECKED/'packet/CURRENT_RESULT_SCOPE.json',
 'CHECKED_LONG_EXIT_OBJECT_ENCODING.json':CHECKED/'packet/OBJECT_ENCODING.json',
 'GENUINE_SOURCE_REVIEW_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json','GENUINE_SOURCE_REVIEW_BINDINGS.json':REVIEW/'packet/CURRENT_GIT_BINDINGS.json',
 'GENUINE_PROOF_AND_INTERFACE_REVIEW.json':REVIEW/'packet/PROOF_AND_INTERFACE_ASSESSMENT.json',
 'SOURCE_READBACK.json':SOURCE/'readback/SOURCE_READBACK.json','SOURCE_CONSTRUCTION.json':SOURCE/'packet/SOURCE_CONSTRUCTION.json',
 'SOURCE_PUBLICATION_COMPLETE.json':SOURCE/'PUBLICATION_COMPLETE.json','GENUINE_REVIEW_PUBLICATION_COMPLETE.json':REVIEW/'PUBLICATION_COMPLETE.json'}.items():transfer(path,'reference/'+name)
template=copy.deepcopy(json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text()))
template.update(task=snapshot,source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,source_review_commit=REVIEW_COMMIT,source_review_readback=REVIEW_READBACK,
 prior_consumed_seconds=h['prior_full_history_lower_bound_seconds'],prior_comparable_native_seconds=h['prior_comparable_native_seconds'],
 checked_long_exit_commit=CHECKED_COMMIT,checked_long_exit_readback=CHECKED_READBACK,checked_long_exit_object=parent_pin,accepted_long_exit_stages_allowed=0)
assert template['native_enabled'] is False and template['approved_preparation_commit'] is None and template['root_review_complete'] is False
put('PRELAUNCH_AUTHORITY.template.json',template)
requirements=json.loads((OLD/'ACTIVATION_REQUIREMENTS.json').read_text())
requirements['required_publication_pins'].append('checked_long_exit_reuse');requirements['long_exit_stage_repetition']=False
requirements['authority']='Root only; current same task/fence, native_enabled true, three processes, exact AncestorFilter source/review, all three checked parent components and unchanged limits.'
put('ACTIVATION_REQUIREMENTS.json',requirements)
preparation={'schema':1,'status':'DISABLED_FIRST_ANCESTOR_FILTER_THREE_STAGE_ATTEMPT','source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,
 'source_root':SOURCE_ROOT,'source_readback_root':SOURCE_ROOT+'-readback','task_snapshot':snapshot,
 'source_review_commit':REVIEW_COMMIT,'source_review_readback':REVIEW_READBACK,'targets':[MODULE],'planned_stages':3,
 'checked_inputs':65,'standard_objects':1471,'runtime_components':5,'source_files':2,'source_and_literal_audit_unchanged':True,
 'public_arities':[31,30,32,51],'eight_returned_guards_and_same_j_base_run_retained':True,
 'checked_carrier':inputs['accepted_carrier_component'],'checked_first_exit':inputs['accepted_first_exit_component'],'checked_long_exit':inputs['accepted_long_exit_component'],
 'limits':template['limits'],'prior_full_history_lower_bound_seconds':h['prior_full_history_lower_bound_seconds'],'prior_comparable_native_seconds':h['prior_comparable_native_seconds'],
 'historical_first_wrapper_overhead':'UNKNOWN','all_prior_failures_retained':True,'original153_separate_ledger':h['original153_separate_ledger'],'cost_reset':False,
 'native_enabled':False,'native_calls':0,'accepted_parent_stages_repeated':0,'old_suites_rerun':0,'new_current_controls_pending':True,'fresh_root_authority_pending':True,'P196':'UNDECIDED'}
put('PREPARATION_SCOPE.json',preparation)
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36');flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
plan=[]
for kind,command,queries in [
 ('compile',[str(runtime/'lean4/bin/lean'),*flags,'-o',str(R/'objects'/(MODULE+'.olean')),MODULE+'.lean'],source_queries),
 ('official_replay',[str(runtime/'checker/.lake/build/bin/lean4checker'),MODULE],[]),
 ('literal_audit',[str(runtime/'lean4/bin/lean'),*flags,MODULE+'Audit.lean'],audit_queries)]:
 plan.append({'index':len(plan)+1,'module':MODULE,'stage':kind,'command':command,'cwd':str(R/'source'),'expected_queries':queries,'limits':template['limits']})
put('STAGE_PLAN.json',{'schema':1,'status':'DISABLED_PLAN_ONLY','stages':plan,'search_path':inputs['search_path'],'stop_on_first_failure':True,'native_calls':0})
checks=[]
def check(name,ok,observed=None):
 checks.append({'name':name,'pass':bool(ok),'observed':observed});assert ok,name
check('whole runner inverse',inverse==old_text,len(operations))
check('whole execution and cost engine exact',text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):])
check('current runner parses',isinstance(ast.parse(text),ast.Module))
check('whole input-map inverse',back==baseline)
check('all65 physical hardlinks',len(restored)==65 and all(x['same_device_inode'] for x in restored))
check('inherited64 records exact',[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in inputs['objects'][:64]]==[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in baseline['objects']])
check('new checked LongExit exact',parent_pin==closed['generated_objects'][PARENT] and inputs['objects'][-1]['binding']==parent_pin)
check('all three saved parent stages',[x['stage'] for x in reuse['stages']]==['compile','official_replay','literal_audit'] and all(x['returncode']==0 and not x['timed_out'] and x['object']==parent_pin for x in reuse['stages']))
check('no stray object',{str(x.relative_to(R/'objects')) for x in (R/'objects').rglob('*.olean')}=={x['relative_path'] for x in inputs['objects']})
check('new target absent',MODULE not in {x['module'] for x in inputs['objects']})
check('full runtime map exact',inputs['runtime_and_standard']==baseline['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('exact complete current source',pin(R/'source'/(MODULE+'.lean'))==metadata['source'])
check('exact complete literal audit',pin(R/'source'/(MODULE+'Audit.lean'))==metadata['audit'])
check('actual immutable source locator',source_publication['candidate']['commit']==inputs['source_commit'] and source_publication['candidate']['root']==inputs['source_root'] and source_publication['readback']['commit']==inputs['source_readback'] and source_publication['readback']['root']==inputs['source_readback_root'])
check('actual genuine source and readback locator',review_publication['review']['commit']==REVIEW_COMMIT and review_publication['review']['root']==REVIEW_ROOT and review_publication['readback']['commit']==REVIEW_READBACK)
check('exact source import',re.findall(r'^import (.+)$',source_text,re.M)==[PARENT])
check('exact literal audit import',re.findall(r'^import (.+)$',audit_text,re.M)==[MODULE])
check('all four complete query names',len(source_queries)==4 and len(audit_queries)==4)
check('actual genuine review schema',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['source_changes_requested']==[] and review['compiled'] is False and review['current_public_arities']==[31,30,32,51] and review['additional_public_premises']==[])
check('single new target three stages',len(plan)==3 and {x['module'] for x in plan}=={MODULE})
check('accepted supplier stages excluded',not {PARENT,'LowerFirstExitCarryPorts','ExistingNeutralBandRunSupplier'} & {x['module'] for x in plan})
check('same resource caps',template['limits']==json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text())['limits'])
check('disabled authority',template['native_enabled'] is False and template['root_review_complete'] is False and template['approved_preparation_commit'] is None)
check('historical Root snapshot same task fence',snapshot['agentNumber']==468 and snapshot['fence']==1 and snapshot['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports')
check('full lower history763 exact',h['prior_full_history_lower_bound_seconds']=='763.23987527099588')
check('comparable native509 exact',h['prior_comparable_native_seconds']=='509.04536259299588')
check('whole prior history addition',Decimal('670.06375538599588')+Decimal(closed['current_full_wrapper_seconds'])==Decimal(h['prior_full_history_lower_bound_seconds']))
check('prior failed consumer exact',h['last_canonical_outcome']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['last_canonical_outcome'])
check('earliest overhead remains unknown',h['historical_first_wrapper_overhead']=='UNKNOWN')
check('original153 ledger separate and unchanged',h['original153_separate_ledger']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['original153_separate_ledger'])
check('no cost reset',h['cost_reset'] is False)
check('diagnostic object excluded',h['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']})
for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','objects/'+MODULE+'.olean']:
 check('disabled absent '+n,not (R/n).exists())
put('CURRENT_PREPARATION_DATA.json',{'schema':1,'status':'PASS_DISABLED_ANCESTOR_FILTER_BINDINGS','checks':checks,'passed':len(checks),'failed':0,'old_suites_rerun':0,'runner_calls':0,'native_calls':0})
(R/'README.md').write_text('# Disabled first AncestorFilter validation\n\nThe unchanged genuinely reviewed AncestorFilter source and complete literal audit are prepared for only their own compilation, same-object official replay and full audit. All65 exact input objects are hardlinked from accepted checked inputs, adding only the newly checked LongExit object; no accepted parent stage repeats. The1471 standard objects and five runtime components, full before/after byte and permission guards, CPU0,60-second wall/CPU,8GiB memory and64MiB stack/log limits remain exact. The successful stage engine, cleanup and complete wrapper accounting are unchanged.\n\nLower history763.23987527099588 and comparable native509.04536259299588 retain all earlier failures and unknown earliest overhead. Original153 is separate. The copied task snapshot is historical and supplies no new grant. Current Root controls, a fresh unexpired authority and complete enabled readback are required before launch. No native, author77 or historical suite was run in this preparation.\n')
names=sorted(str(x.relative_to(R)) for x in R.rglob('*') if x.is_file() and not x.is_relative_to(PK) and not x.is_relative_to(R/'objects') and x.name!='PUBLICATION_BUNDLE.json')
for name in names:transfer(R/name,'packet/'+name)
files={n:(PK/n).read_text() for n in names};rows=[{'path':n,**pin(PK/n)} for n in names]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':preparation['status'],'files':len(rows),'checks':len(checks),'runner_operations':len(operations),'runner':pin(R/'verify_three_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'native_calls':0}))
