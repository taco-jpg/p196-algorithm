from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,re,shutil

R=Path(__file__).resolve().parent;PK=R/'packet'
OLD=Path('/workspace/scratch/uniform-lower-first-exit-consumer-retry172')
CHECKED=Path('/workspace/scratch/uniform-lower-first-exit-consumer-checked172')
SOURCE=Path('/workspace/scratch/uniform-lower-long-exit-carry-ports-0001')
REVIEW=Path('/workspace/scratch/root468-long-exit-review170')
CLAIM_SOURCE=Path('/workspace/scratch/root468-first-exit-retry-controls172/ROOT_CONSUMER_RETRY_GRANT.json')
SOURCE_COMMIT='45950fe70eb410ec288389a95c8fab237c1804ee'
SOURCE_READBACK='64b5f2fed84dd6269cebc75d63ca2caa4d4a0416'
SOURCE_ROOT='research/checkpoints/f86-lower-long-exit-carry-ports-source'
REVIEW_COMMIT='e7adf054bdf21f5a6ba7285b5727558cce45eb62'
REVIEW_READBACK='cc133b15d11b635e342c64d6d0b560ed92ebb78d'
CHECKED_COMMIT='26cbe35a1587687641ae12516133451272af1bc8'
CHECKED_READBACK='4ce2aea67347e47c7d698ea445b0b61c1b7fa018'
MODULE='LowerLongExitCarryPorts';PARENT='LowerFirstExitCarryPorts'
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

snapshot=json.loads(CLAIM_SOURCE.read_text())['task'];claim={'task':snapshot}
assert snapshot['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports' and snapshot['agentNumber']==468 and snapshot['fence']==1
put('ACTUAL_NATIVE_CLAIM.json',claim)
put('CLAIM_SNAPSHOT_BINDING.json',{'schema':1,'source_path':str(CLAIM_SOURCE),'source_binding':pin(CLAIM_SOURCE),'selected_field':'task','exact_selected_value':snapshot,
 'qualification':'Only the Root-issued same-task/fence snapshot is reused. Its prior grant was consumed by4913 and provides no authority for this preparation. Fresh current Root authorization is required.'})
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
assert parent_pin['bytes']==4019816 and parent_pin['sha256']=='1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7'
link(parent_object,R/'objects'/(PARENT+'.olean'))
inputs['objects'].append({'module':PARENT,'relative_path':PARENT+'.olean','path':str(R/'objects'/(PARENT+'.olean')),
 'restoration_source':str(parent_object),'historical_original_path':str(parent_object),'binding':parent_pin,
 'permissions':parent_object.stat().st_mode&0o777,'method':'exact_checked_component_hardlink','accepted_component_commit':CHECKED_COMMIT,'accepted_component_readback':CHECKED_READBACK})
restored.append({'module':PARENT,'path':str(R/'objects'/(PARENT+'.olean')),'source':str(parent_object),'binding':parent_pin,'same_device_inode':True})
source_path=SOURCE/'packet'/(MODULE+'.lean');audit_path=SOURCE/'packet'/(MODULE+'Audit.lean')
metadata=json.loads((SOURCE/'packet/SOURCE_CONSTRUCTION.json').read_text())
assert pin(source_path)==metadata['source'] and pin(audit_path)==metadata['audit']
source_text=source_path.read_text();audit_text=audit_path.read_text()
source_queries=['P196.Research.LowerLongExitCarryPorts.'+x for x in re.findall(r'^#print axioms (.+)$',source_text,re.M)]
audit_queries=re.findall(r'^#print axioms (.+)$',audit_text,re.M)
assert source_queries==['P196.Research.LowerLongExitCarryPorts.same_lower_long_exit_carry_ports','P196.Research.LowerLongExitCarryPorts.same_u26_nine_one_fourteen_lower_long_exit_carry_ports']
assert audit_queries==['literal_same_lower_long_exit_carry_ports','literal_same_u26_nine_one_fourteen_lower_long_exit_carry_ports']
transfer(source_path,'source/'+MODULE+'.lean');transfer(audit_path,'source/'+MODULE+'Audit.lean')
inputs['sources']={k:{'path':str(R/'source'/p.name),'relative_path':p.name,'binding':pin(p),'permissions':p.stat().st_mode&0o777,'immutable_candidate_path':p.name} for k,p in [('consumer_source',source_path),('consumer_audit',audit_path)]}
inputs['targets']=[{'module':MODULE,'source_key':'consumer_source','audit_key':'consumer_audit','query_namespace':'P196.Research.LowerLongExitCarryPorts.',
 'imports':[PARENT],'source_queries':source_queries,'audit_queries':audit_queries}]
inputs.update(status='DISABLED_LONG_EXIT_FIRST_THREE_STAGE_ATTEMPT',source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,
 source_root=SOURCE_ROOT,source_readback_root=SOURCE_ROOT+'-readback',object_count=64,
 explicit_imports={MODULE:[PARENT]},explicit_project_imports={MODULE:[PARENT]},
 accepted_first_exit_component={'commit':CHECKED_COMMIT,'readback':CHECKED_READBACK,'module':PARENT,'object':parent_pin,'repeat_stages_allowed':0})
inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
put('INPUT_BINDINGS.json',inputs)
put('INPUT_RESTORATION.json',{'schema':1,'objects':restored,'exact64_hardlinks':True,'runtime_map_changed':False,'new_first_exit_object_stream_hash_verified':True,
 'prior63_content_rehashes_in_preparation':0,'qualification':'Same physical checked input inodes. All64 byte/mode checks remain mandatory before and after each new stage.'})
back=copy.deepcopy(inputs)
for k in ['status','source_commit','source_readback','source_root','source_readback_root','object_count','targets','sources','explicit_imports','explicit_project_imports']:back[k]=copy.deepcopy(baseline[k])
back.pop('accepted_first_exit_component');back['objects'].pop()
for x,old in zip(back['objects'],baseline['objects']):x['path']=old['path'];x['restoration_source']=old['restoration_source']
back['search_path']['LEAN_PATH']=baseline['search_path']['LEAN_PATH'];assert back==baseline
put('INPUT_MAP_EXACT_DELTA.json',{'schema':1,'baseline':pin(OLD/'INPUT_BINDINGS.json'),'current':pin(R/'INPUT_BINDINGS.json'),'whole_structural_inverse_exact':True,
 'changes':['current reviewed LongExit source/root/readback and unchanged complete source/audit files','one new target with exact2+2 query names','63 input paths/restoration pointers','append exact checked FirstExit','count64','owned LEAN_PATH','accepted FirstExit receipt'],
 'inherited63_order_bindings_modes_exact':True,'complete_runtime1476_exact':True,'accepted_carrier_record_unchanged_except_paths':True})
reuse={'schema':1,'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','outcome_commit':CHECKED_COMMIT,'outcome_readback':CHECKED_READBACK,'module':PARENT,
 'source_commit':closed['source_commit'],'source_readback':closed['source_readback'],'object':parent_pin,'saved_report':pin(OLD/'LEAN_VERIFICATION.json'),
 'stages':closed['stages'],'same_object_for_all_stages':True,'repeat_stages_allowed':0,'canonical_global_pool_admission':False}
put('CHECKED_FIRST_EXIT_REUSE.json',reuse)
transfer(OLD/'CHECKED_CARRIER_REUSE.json','CHECKED_CARRIER_REUSE.json')
h=copy.deepcopy(json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text()));h['historical_previous_scope']=h['scope']
h['scope']='Lower carry-ports history; first LongExit compile, official replay and full literal audit, with both checked inputs reused.'
h['prior_native_attempts']+=1;h['prior_full_history_lower_bound_seconds']=closed['full_history_cost_lower_bound_seconds'];h['prior_comparable_native_seconds']=closed['comparable_native_history_seconds']
h['last_checked_first_exit']={'commit':CHECKED_COMMIT,'readback':CHECKED_READBACK,'session':4913,'status':closed['status'],'report_binding':pin(OLD/'LEAN_VERIFICATION.json'),
 'full_wrapper_seconds':closed['current_full_wrapper_seconds'],'comparable_native_seconds':closed['current_comparable_native_seconds'],'object':parent_pin,'native_processes_started':3,'accepted_carrier_stages_repeated':0}
put('PRIOR_ATTEMPT_HISTORY.json',h)

old_text=(OLD/'verify_three_stages.py').read_text();text=old_text;operations=[]
def replace(a,b,label):
 global text
 assert text.count(a)==1,label
 text=text.replace(a,b,1);operations.append({'label':label,'old':a,'new':b,'count':1})
replace("len(inputs['objects'])==63","len(inputs['objects'])==64",'one checked parent added')
replace("'input_objects':63","'input_objects':64",'current static report count')
for a,b,label in [('e4067759944d385ff658e62d714e6b2e4215780b',SOURCE_COMMIT,'current LongExit source'),('b2f62a6c97134c9f1c6e1417edcaa9e06a4e515c',SOURCE_READBACK,'current LongExit readback'),
 ('research/checkpoints/f86-lower-first-exit-emission-scalar-repair171',SOURCE_ROOT,'actual source root'),('05a38493c07f93d3ce087f575160ef012437b6f3',REVIEW_COMMIT,'genuine LongExit source review'),('2a3e25d41590fcd63d2c936a9159658e8be7b020',REVIEW_READBACK,'genuine review readback')]:replace(a,b,label)
replace("('checked_carrier_reuse','CHECKED_CARRIER_REUSE.json')","('checked_carrier_reuse','CHECKED_CARRIER_REUSE.json'),('checked_first_exit_reuse','CHECKED_FIRST_EXIT_REUSE.json')",'both checked parent receipts in publication binding')
replace("assert [x['module'] for x in targets]==['LowerFirstExitCarryPorts']\nassert inputs['explicit_imports']=={'LowerFirstExitCarryPorts':['LowerNineFiniteMatchedExit','ExistingNeutralBandRunSupplier']}",
 "assert [x['module'] for x in targets]==['LowerLongExitCarryPorts']\nassert inputs['explicit_imports']=={'LowerLongExitCarryPorts':['LowerFirstExitCarryPorts']}",'only LongExit target and exact import')
replace("Decimal('539.00140347399588')","Decimal('670.06375538599588')",'complete lower history670 retained')
replace("Decimal('344.15344160399588')","Decimal('450.45655887499588')",'comparable native450 retained')
replace("assert 'LowerFirstExitCarryPorts' not in {x['module'] for x in inputs['objects']}","assert 'LowerLongExitCarryPorts' not in {x['module'] for x in inputs['objects']}",'new target not preexisting')
replace("assert source_review['accepted_carrier_component']==carrier_reuse['outcome_commit']\nassert source_review['accepted_carrier_replay_repetition_allowed'] is False\n",'''first_exit=[x for x in inputs['objects'] if x['module']=='LowerFirstExitCarryPorts']
assert len(first_exit)==1
first_exit_reuse=json.loads((root/'CHECKED_FIRST_EXIT_REUSE.json').read_text())
assert first_exit_reuse['outcome_commit']=='26cbe35a1587687641ae12516133451272af1bc8'
assert first_exit_reuse['outcome_readback']=='4ce2aea67347e47c7d698ea445b0b61c1b7fa018'
assert first_exit_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and first_exit_reuse['repeat_stages_allowed']==0
assert first_exit_reuse['object']==first_exit[0]['binding']==inputs['accepted_first_exit_component']['object']
assert first_exit[0]['binding']=={'bytes':4019816,'sha256':'1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7','git_blob_sha1':'a29abf6170cbc1dd6e4329a86473df9499dc6e2c','mode':'100644'}
assert [x['stage'] for x in first_exit_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==first_exit[0]['binding'] for x in first_exit_reuse['stages'])
assert history['last_checked_first_exit']['commit']==first_exit_reuse['outcome_commit']
assert history['last_checked_first_exit']['object']==first_exit[0]['binding']
''','checked FirstExit supplier replaces repair-specific review selector')
inverse=text
for op in reversed(operations):
 assert inverse.count(op['new'])==1,op['label'];inverse=inverse.replace(op['new'],op['old'],1)
assert inverse==old_text;ast.parse(text)
assert text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):]
(R/'verify_three_stages.py').write_text(text)
put('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline_path':str(OLD/'verify_three_stages.py'),'baseline':pin(OLD/'verify_three_stages.py'),'current':pin(R/'verify_three_stages.py'),
 'operations':operations,'whole_inverse_exact':True,'execution_resource_cleanup_postcheck_log_accounting_engine_exact':True,'native_calls':0})
transfer(REVIEW/'packet/SOURCE_REVIEW.json','SOURCE_REVIEW.json');review=json.loads((R/'SOURCE_REVIEW.json').read_text())
assert review['candidate']==SOURCE_COMMIT and review['readback']==SOURCE_READBACK
put('SOURCE_REVIEW_BINDING.json',{'schema':1,'commit':REVIEW_COMMIT,'root':'research/checkpoints/f86-lower-long-exit-root-source-review170',
 'readback_commit':REVIEW_READBACK,'readback_root':'research/checkpoints/f86-lower-long-exit-root-source-review170-readback',
 'main':pin(REVIEW/'packet/SOURCE_REVIEW.json'),'readback':pin(REVIEW/'readback/SOURCE_READBACK.json'),
 'source_approval_status':review['status'],'control_review_pending':True,'native_authority_pending':True})
for name,path in {
 'BASELINE_THREE_STAGE_RUNNER.py':OLD/'verify_three_stages.py','CHECKED_FIRST_EXIT_REPORT.json':OLD/'LEAN_VERIFICATION.json',
 'CHECKED_FIRST_EXIT_READBACK.json':CHECKED/'readback/SOURCE_READBACK.json','CHECKED_FIRST_EXIT_SCOPE.json':CHECKED/'packet/CURRENT_RESULT_SCOPE.json',
 'GENUINE_SOURCE_REVIEW_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json','GENUINE_SOURCE_REVIEW_BINDING.json':REVIEW/'packet/COMPLETE_BINDING.json',
 'GENUINE_LITERAL_INTERFACE_REVIEW.json':REVIEW/'packet/FINAL_INTERFACE_ASSESSMENT.json',
 'SOURCE_READBACK.json':SOURCE/'readback/SOURCE_READBACK.json','SOURCE_CONSTRUCTION.json':SOURCE/'packet/SOURCE_CONSTRUCTION.json',
 'CHECKED_FIRST_EXIT_TWO_GROUP_CORRECTION.json':OLD/'reference/SOURCE_CORRECTION.json'}.items():transfer(path,'reference/'+name)
template=copy.deepcopy(json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text()))
template.update(task=snapshot,source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,source_review_commit=REVIEW_COMMIT,source_review_readback=REVIEW_READBACK,
 prior_consumed_seconds=h['prior_full_history_lower_bound_seconds'],prior_comparable_native_seconds=h['prior_comparable_native_seconds'],
 checked_first_exit_commit=CHECKED_COMMIT,checked_first_exit_readback=CHECKED_READBACK,checked_first_exit_object=parent_pin,
 accepted_first_exit_stages_allowed=0)
assert template['native_enabled'] is False and template['approved_preparation_commit'] is None and template['root_review_complete'] is False
put('PRELAUNCH_AUTHORITY.template.json',template)
requirements=json.loads((OLD/'ACTIVATION_REQUIREMENTS.json').read_text())
requirements['required_publication_pins'].append('checked_first_exit_reuse');requirements['first_exit_stage_repetition']=False
requirements['authority']='Root only; current same task/fence, native_enabled true, three processes, exact LongExit source/review, both checked parent components and unchanged limits.'
put('ACTIVATION_REQUIREMENTS.json',requirements)
preparation={'schema':1,'status':'DISABLED_FIRST_LONG_EXIT_THREE_STAGE_ATTEMPT','source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,
 'source_root':SOURCE_ROOT,'source_readback_root':SOURCE_ROOT+'-readback','task_snapshot':snapshot,
 'source_review_commit':REVIEW_COMMIT,'source_review_readback':REVIEW_READBACK,'targets':[MODULE],'planned_stages':3,
 'checked_inputs':64,'standard_objects':1471,'runtime_components':5,'source_files':2,'source_and_literal_audit_unchanged':True,
 'generic_arguments':23,'actual_arguments':51,'eight_returned_guards_and_same_j_base_run_retained':True,
 'checked_carrier':inputs['accepted_carrier_component'],'checked_first_exit':inputs['accepted_first_exit_component'],
 'limits':template['limits'],'prior_full_history_lower_bound_seconds':h['prior_full_history_lower_bound_seconds'],
 'prior_comparable_native_seconds':h['prior_comparable_native_seconds'],'historical_first_wrapper_overhead':'UNKNOWN',
 'all_prior_failures_retained':True,'original153_separate_ledger':h['original153_separate_ledger'],'cost_reset':False,
 'native_enabled':False,'native_calls':0,'accepted_parent_stages_repeated':0,'old_suites_rerun':0,
 'new_current_controls_pending':True,'fresh_root_authority_pending':True,'P196':'UNDECIDED'}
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
check('execution and charge engine exact',text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):])
check('current runner parses',isinstance(ast.parse(text),ast.Module))
check('whole input-map inverse',back==baseline)
check('same64 physical inodes',len(restored)==64 and all(x['same_device_inode'] for x in restored))
check('inherited63 ordered records exact',[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in inputs['objects'][:63]]==[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in baseline['objects']])
check('new checked parent exact',parent_pin==closed['generated_objects'][PARENT] and inputs['objects'][-1]['binding']==parent_pin)
check('saved three parent stages exact',[x['stage'] for x in reuse['stages']]==['compile','official_replay','literal_audit'] and all(x['returncode']==0 and not x['timed_out'] and x['object']==parent_pin for x in reuse['stages']))
check('no stray object',{str(x.relative_to(R/'objects')) for x in (R/'objects').rglob('*.olean')}=={x['relative_path'] for x in inputs['objects']})
check('new target absent',MODULE not in {x['module'] for x in inputs['objects']})
check('complete runtime map exact',inputs['runtime_and_standard']==baseline['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('whole current source exact',pin(R/'source'/(MODULE+'.lean'))==metadata['source'])
check('whole current literal audit exact',pin(R/'source'/(MODULE+'Audit.lean'))==metadata['audit'])
check('actual immutable root commit and readback',inputs['source_root']==SOURCE_ROOT and inputs['source_readback_root']==SOURCE_ROOT+'-readback' and inputs['source_commit']==SOURCE_COMMIT and inputs['source_readback']==SOURCE_READBACK)
check('exact direct source import',re.findall(r'^import (.+)$',source_text,re.M)==[PARENT])
check('exact audit import',re.findall(r'^import (.+)$',audit_text,re.M)==[MODULE])
check('all complete public query names',len(source_queries)==2 and len(audit_queries)==2)
check('genuine current source review',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['source_changes_requested']==0 and review['compiled'] is False)
check('only new target three stages',len(plan)==3 and {x['module'] for x in plan}=={MODULE})
check('both checked suppliers excluded from stages',not {PARENT,'ExistingNeutralBandRunSupplier'} & {x['module'] for x in plan})
check('same resource caps',template['limits']==json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text())['limits'])
check('all disabled',template['native_enabled'] is False and template['root_review_complete'] is False and template['approved_preparation_commit'] is None)
check('Root snapshot same task fence',snapshot['agentNumber']==468 and snapshot['fence']==1 and snapshot['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports')
check('full lower history670 exact',h['prior_full_history_lower_bound_seconds']=='670.06375538599588')
check('comparable native450 exact',h['prior_comparable_native_seconds']=='450.45655887499588')
check('current history addition exact',Decimal('539.00140347399588')+Decimal(closed['current_full_wrapper_seconds'])==Decimal(h['prior_full_history_lower_bound_seconds']))
check('prior failed consumer retained',h['last_canonical_outcome']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['last_canonical_outcome'])
check('earliest overhead remains unknown',h['historical_first_wrapper_overhead']=='UNKNOWN')
check('original153 ledger separate unchanged',h['original153_separate_ledger']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['original153_separate_ledger'])
check('no cost reset',h['cost_reset'] is False)
check('no diagnostic object',h['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']})
for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','objects/'+MODULE+'.olean']:
 check('disabled absent '+n,not (R/n).exists())
put('CURRENT_PREPARATION_DATA.json',{'schema':1,'status':'PASS_DISABLED_LONG_EXIT_BINDINGS','checks':checks,'passed':len(checks),'failed':0,'old_suites_rerun':0,'runner_calls':0,'native_calls':0})
(R/'README.md').write_text('# Disabled first LongExit validation\n\nThe unchanged reviewed LongExit source and complete literal audit are prepared for only their own compilation, same-object official replay and full audit. Both canonical carrier and repaired FirstExit are exact checked input objects, restored by hardlinks; no accepted stage repeats. The64 checked inputs,1471 standard objects and five runtime components retain the same before/after guards. CPU0,60-second wall/CPU,8GiB memory and64MiB stack/log limits, stop-on-first-failure, cleanup and full-wrapper accounting are unchanged.\n\nThe full lower-history lower bound670.06375538599588 and comparable native450.45655887499588 are retained with earliest overhead UNKNOWN and all prior failures unchanged. Original153 accounting is separate. The saved Root task snapshot is not a new grant. Current independent controls, fresh unexpired Root authorization and complete enabled readback are required before any launch. No native or historical suite was run in this preparation.\n')
names=sorted(str(x.relative_to(R)) for x in R.rglob('*') if x.is_file() and not x.is_relative_to(PK) and not x.is_relative_to(R/'objects') and x.name!='PUBLICATION_BUNDLE.json')
for name in names:transfer(R/name,'packet/'+name)
files={n:(PK/n).read_text() for n in names};rows=[{'path':n,**pin(PK/n)} for n in names]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':preparation['status'],'files':len(rows),'checks':len(checks),'runner_operations':len(operations),'runner':pin(R/'verify_three_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'native_calls':0}))
