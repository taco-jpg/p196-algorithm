from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os, re, shutil

R=Path(__file__).resolve().parent; PACKET=R/'packet'
OLD=Path('/workspace/scratch/uniform-lower-carrier-first-exit-canonical-retry171')
OUTCOME=Path('/workspace/scratch/uniform-lower-canonical-carrier-success-first-exit-failure171')
REPAIR=Path('/workspace/scratch/uniform-lower-first-exit-scalar-repair171')
REVIEW=Path('/workspace/scratch/root468-first-exit-repair-review172')
CLAIMS=Path('/workspace/scratch/root468-claims-current172.json')
SOURCE_COMMIT='e4067759944d385ff658e62d714e6b2e4215780b'
SOURCE_READBACK='b2f62a6c97134c9f1c6e1417edcaa9e06a4e515c'
SOURCE_ROOT='research/checkpoints/f86-lower-first-exit-emission-scalar-repair171'
REVIEW_COMMIT='05a38493c07f93d3ce087f575160ef012437b6f3'
REVIEW_READBACK='2a3e25d41590fcd63d2c936a9159658e8be7b020'
OUTCOME_COMMIT='6f37abc8deb6750001835058890ecf78af04b14c'
OUTCOME_READBACK='c08a9a228945d10c4ec470c3db90863c5c329bf1'
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def put(name,value):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n')
def transfer(path,name):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,p)
 assert p.read_bytes()==Path(path).read_bytes()
def link(path,new):
 path=Path(path);new=Path(new);new.parent.mkdir(parents=True,exist_ok=True)
 if not new.exists():os.link(path,new)
 assert (path.stat().st_dev,path.stat().st_ino)==(new.stat().st_dev,new.stat().st_ino)

claim=json.loads(CLAIMS.read_text())['root166_lower_matched_ports_claim']
assert claim['task']['agentNumber']==468 and claim['task']['fence']==1
assert claim['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports'
assert claim['task']['status']=='active' and claim['task']['resultEventId'] is None
put('ACTUAL_NATIVE_CLAIM.json',claim)
put('CLAIM_SNAPSHOT_BINDING.json',{'schema':1,'source_path':str(CLAIMS),'binding':pin(CLAIMS),'key':'root166_lower_matched_ports_claim','exact_selected_value':claim,'qualification':'Root-supplied historical issuance snapshot. Live renewal and a separate current authorization remain Root-owned.'})
baseline_inputs=json.loads((OLD/'INPUT_BINDINGS.json').read_text());inputs=copy.deepcopy(baseline_inputs)
restored=[]
for x in inputs['objects']:
 old=Path(x['path']);new=R/'objects'/x['relative_path'];link(old,new)
 assert new.stat().st_size==x['binding']['bytes'] and new.stat().st_mode&0o777==x['permissions']
 x['path']=str(new);x['restoration_source']=str(old)
 restored.append({'module':x['module'],'source':str(old),'path':str(new),'binding':x['binding'],'same_device_inode':True})
closed=json.loads((OLD/'LEAN_VERIFICATION.json').read_text())
scope=json.loads((OUTCOME/'packet/CURRENT_RESULT_SCOPE.json').read_text())
assert closed['status']=='FAILED' and len(closed['stages'])==4 and closed['native_processes_started']==4
carrier='ExistingNeutralBandRunSupplier';consumer='LowerFirstExitCarryPorts'
component=closed['components'][carrier]
assert component['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
carrier_object=OLD/'objects'/(carrier+'.olean');binding=pin(carrier_object)
assert binding==component['object']==closed['generated_objects'][carrier]
assert binding['bytes']==847456 and binding['sha256']=='6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b'
assert binding['git_blob_sha1']=='4d1669964f2d4466a6067ffa33d7fec3903576b6'
link(carrier_object,R/'objects'/(carrier+'.olean'))
carrier_input={'module':carrier,'relative_path':carrier+'.olean','path':str(R/'objects'/(carrier+'.olean')),
 'restoration_source':str(carrier_object),'historical_original_path':str(carrier_object),'binding':binding,
 'permissions':carrier_object.stat().st_mode&0o777,'method':'exact_checked_component_hardlink',
 'accepted_component_commit':OUTCOME_COMMIT,'accepted_component_readback':OUTCOME_READBACK}
inputs['objects'].append(carrier_input)
restored.append({'module':carrier,'source':str(carrier_object),'path':carrier_input['path'],'binding':binding,'same_device_inode':True})
inputs['targets']=[copy.deepcopy(baseline_inputs['targets'][1])]
inputs['sources']={k:copy.deepcopy(baseline_inputs['sources'][k]) for k in ['consumer_source','consumer_audit']}
for k,x in inputs['sources'].items():
 path=REPAIR/'packet'/x['relative_path'];transfer(path,'source/'+x['relative_path'])
 x['path']=str(R/'source'/x['relative_path']);x['binding']=pin(path);x['immutable_candidate_path']=x['relative_path']
inputs.update(status='DISABLED_CONSUMER_ONLY_SCALAR_REPAIR_RETRY',source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,
 source_root=SOURCE_ROOT,source_readback_root=SOURCE_ROOT+'-readback',object_count=63,
 explicit_imports={consumer:inputs['targets'][0]['imports']},explicit_project_imports={consumer:inputs['targets'][0]['imports']},
 accepted_carrier_component={'commit':OUTCOME_COMMIT,'readback':OUTCOME_READBACK,'module':carrier,'object':binding,'repeat_stages_allowed':0},
 diagnostic_object_used=False)
inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
put('INPUT_BINDINGS.json',inputs)
put('INPUT_RESTORATION.json',{'schema':1,'objects':restored,'exact63_hardlinks':True,'runtime_map_changed':False,
 'diagnostic_object_used':False,'full_new_carrier_hash_verified':True,'old62_content_rehashes_in_preparation':0,
 'qualification':'The original62 are the same physical inodes as the closed checked run. The new canonical carrier is independently streamed against the exact three-stage report. All63 full byte/mode checks remain mandatory before and after each future stage.'})
back=copy.deepcopy(inputs)
for k in ['status','source_commit','source_readback','source_root','source_readback_root','object_count','targets','sources','explicit_imports','explicit_project_imports']:
 back[k]=copy.deepcopy(baseline_inputs[k])
back.pop('accepted_carrier_component');back['objects'].pop()
for x,old in zip(back['objects'],baseline_inputs['objects']):x['path']=old['path'];x['restoration_source']=old['restoration_source']
back['search_path']['LEAN_PATH']=baseline_inputs['search_path']['LEAN_PATH']
assert back==baseline_inputs
put('INPUT_MAP_EXACT_DELTA.json',{'schema':1,'baseline':pin(OLD/'INPUT_BINDINGS.json'),'current':pin(R/'INPUT_BINDINGS.json'),
 'whole_structural_inverse_exact':True,'changes':['current repaired source identity and two source paths/pins','one consumer target and its unchanged imports/queries','62 owned object paths/restoration pointers','append exact accepted canonical carrier','object_count63','owned LEAN_PATH','explicit accepted carrier receipt'],
 'inherited62_order_bindings_modes_exact':True,'runtime1476_exact':True,'consumer_audit_exact':inputs['sources']['consumer_audit']['binding']==baseline_inputs['sources']['consumer_audit']['binding']})
reuse={'schema':1,'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','outcome_commit':OUTCOME_COMMIT,'outcome_readback':OUTCOME_READBACK,
 'module':carrier,'object':binding,'saved_report':pin(OLD/'LEAN_VERIFICATION.json'),'stages':closed['stages'][:3],
 'source':baseline_inputs['sources']['carrier_source']['binding'],'literal_audit':baseline_inputs['sources']['carrier_audit']['binding'],
 'same_object_for_all_stages':True,'repeat_stages_allowed':0,'canonical_global_pool_admission':False,'failed_consumer_accepted':False}
put('CHECKED_CARRIER_REUSE.json',reuse)
h=copy.deepcopy(json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text()))
h['historical_previous_scope']=h['scope'];h['scope']='Lower carry-ports history; repaired FirstExit consumer only, three stages, exact accepted carrier reused.'
h['prior_native_attempts']+=1
h['prior_full_history_lower_bound_seconds']=closed['full_history_cost_lower_bound_seconds']
h['prior_comparable_native_seconds']=closed['comparable_native_history_seconds']
assert h['prior_full_history_lower_bound_seconds']=='539.00140347399588' and h['prior_comparable_native_seconds']=='344.15344160399588'
h['last_canonical_outcome']={'commit':OUTCOME_COMMIT,'readback':OUTCOME_READBACK,'session':97222,'status':closed['status'],
 'report_binding':pin(OLD/'LEAN_VERIFICATION.json'),'full_wrapper_seconds':closed['current_full_wrapper_seconds'],
 'comparable_native_seconds':closed['current_comparable_native_seconds'],'carrier':component,'consumer_failure':closed['stages'][3],
 'consumer_object':None,'consumer_replay_started':False,'consumer_audit_started':False,'failed_sorryAx_rejected':True}
put('PRIOR_ATTEMPT_HISTORY.json',h)

text=(OLD/'verify_six_stages.py').read_text();old_text=text;operations=[]
def replace(a,b,label):
 global text
 assert text.count(a)==1,label
 text=text.replace(a,b,1);operations.append({'label':label,'old':a,'new':b,'count':1})
replace("len(inputs['objects'])==62 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==4","len(inputs['objects'])==63 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2",'exact63 inputs and two current source files')
replace("{'input_objects':62,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}","{'input_objects':63,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}",'current static check report counts')
for a,b,label in [
 ('af6ce8dbc8074e0455e6579456b75ba4029dfbc5',SOURCE_COMMIT,'repaired source commit'),
 ('67f41d82eca3c8cc84359d85ed5b0e07ba58e03b',SOURCE_READBACK,'repaired source readback'),
 ('research/checkpoints/f86-existing-neutral-run-import-adaptation-source',SOURCE_ROOT,'current source root'),
 ('cf9148d12db4016d14885a8ee3d8c13bfd43d73f',REVIEW_COMMIT,'genuine current source review'),
 ('71faa36af9430f76d4d023f5f9e72ee3a963430c',REVIEW_READBACK,'genuine current review readback')]:replace(a,b,label)
replace("authority['new_processes_allowed']==6","authority['new_processes_allowed']==3",'only three new processes')
replace("('runner','verify_six_stages.py')","('runner','verify_three_stages.py')",'current runner name')
replace("('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json')","('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json'),('checked_carrier_reuse','CHECKED_CARRIER_REUSE.json')",'whole checked carrier receipt pinned by enabled publication')
replace("assert [x['module'] for x in targets]==['ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts']\nassert inputs['explicit_imports']=={\n    'ExistingNeutralBandRunSupplier':['P196.Foundations.LychrelDigitSums'],\n    'LowerFirstExitCarryPorts':['LowerNineFiniteMatchedExit','ExistingNeutralBandRunSupplier']}",
 "assert [x['module'] for x in targets]==['LowerFirstExitCarryPorts']\nassert inputs['explicit_imports']=={'LowerFirstExitCarryPorts':['LowerNineFiniteMatchedExit','ExistingNeutralBandRunSupplier']}",'consumer-only exact target and import contracts')
replace("Decimal('461.43861843599588')","Decimal('539.00140347399588')",'full lower history retained')
replace("Decimal('299.13194506099588')","Decimal('344.15344160399588')",'comparable native history retained')
replace("assert not {'ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts'} & {x['module'] for x in inputs['objects']}\n",'''assert 'LowerFirstExitCarryPorts' not in {x['module'] for x in inputs['objects']}
carrier=[x for x in inputs['objects'] if x['module']=='ExistingNeutralBandRunSupplier']
assert len(carrier)==1
carrier_reuse=json.loads((root/'CHECKED_CARRIER_REUSE.json').read_text())
assert carrier_reuse['outcome_commit']=='6f37abc8deb6750001835058890ecf78af04b14c'
assert carrier_reuse['outcome_readback']=='c08a9a228945d10c4ec470c3db90863c5c329bf1'
assert carrier_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and carrier_reuse['repeat_stages_allowed']==0
assert carrier_reuse['object']==carrier[0]['binding']==inputs['accepted_carrier_component']['object']
assert carrier[0]['binding']=={'bytes':847456,'sha256':'6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b','git_blob_sha1':'4d1669964f2d4466a6067ffa33d7fec3903576b6','mode':'100644'}
assert [x['stage'] for x in carrier_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==carrier[0]['binding'] for x in carrier_reuse['stages'])
assert history['last_canonical_outcome']['commit']==carrier_reuse['outcome_commit']
assert history['last_canonical_outcome']['carrier']['object']==carrier[0]['binding']
assert source_review['accepted_carrier_component']==carrier_reuse['outcome_commit']
assert source_review['accepted_carrier_replay_repetition_allowed'] is False
''','exact checked canonical carrier reuse and failed consumer exclusion')
replace("'target_count':2,'planned_stages':6","'target_count':1,'planned_stages':3",'current report one target three stages')
replace('assert len(stages)==6','assert len(stages)==3','three-stage plan only')
recovered=text
for op in reversed(operations):
 assert recovered.count(op['new'])==1,op['label'];recovered=recovered.replace(op['new'],op['old'],1)
assert recovered==old_text;ast.parse(text)
assert text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):]
(R/'verify_three_stages.py').write_text(text)
put('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline_path':str(OLD/'verify_six_stages.py'),'baseline':pin(OLD/'verify_six_stages.py'),
 'current':pin(R/'verify_three_stages.py'),'operations':operations,'whole_inverse_exact':True,
 'resource_launcher_wait_cleanup_postcheck_log_validation_accounting_engine_exact':True,'native_calls':0})

transfer(REVIEW/'packet/SOURCE_REVIEW.json','SOURCE_REVIEW.json')
review=json.loads((R/'SOURCE_REVIEW.json').read_text())
assert review['candidate']==SOURCE_COMMIT and review['readback']==SOURCE_READBACK and review['compiled'] is False
put('SOURCE_REVIEW_BINDING.json',{'schema':1,'commit':REVIEW_COMMIT,'root':'research/checkpoints/f86-lower-first-exit-emission-root-review172',
 'readback_commit':REVIEW_READBACK,'readback_root':'research/checkpoints/f86-lower-first-exit-emission-root-review172-readback',
 'main':pin(REVIEW/'packet/SOURCE_REVIEW.json'),'readback':pin(REVIEW/'readback/SOURCE_READBACK.json'),
 'source_approval_status':review['status'],'control_review_pending':True,'native_authority_pending':True})
references={
 'BASELINE_SIX_STAGE_RUNNER.py':OLD/'verify_six_stages.py',
 'CLOSED_CANONICAL_REPORT.json':OLD/'LEAN_VERIFICATION.json',
 'CLOSED_CANONICAL_SCOPE.json':OUTCOME/'packet/CURRENT_RESULT_SCOPE.json',
 'CLOSED_CANONICAL_READBACK.json':OUTCOME/'readback/SOURCE_READBACK.json',
 'CLOSED_CANONICAL_EXEC_RECEIPTS.json':OLD/'EXEC_RECEIPTS.json',
 'FAILED_CONSUMER.log':OLD/'04_compile.log',
 'SOURCE_CORRECTION.json':REPAIR/'packet/SOURCE_CORRECTION.json',
 'SOURCE_CORRECTION_READBACK.json':REPAIR/'readback/SOURCE_READBACK.json',
 'SOURCE_REVIEW_COMPLETE_BINDING.json':REVIEW/'packet/COMPLETE_BINDING.json',
 'SOURCE_REVIEW_EXACT_CORRECTION.json':REVIEW/'packet/EXACT_SOURCE_CORRECTION_REVIEW.json',
 'SOURCE_REVIEW_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json'}
for name,path in references.items():transfer(path,'reference/'+name)
template=copy.deepcopy(json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text()))
template.update(task=claim['task'],source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,
 source_review_commit=REVIEW_COMMIT,source_review_readback=REVIEW_READBACK,new_processes_allowed=3,
 prior_consumed_seconds=h['prior_full_history_lower_bound_seconds'],prior_comparable_native_seconds=h['prior_comparable_native_seconds'],
 checked_carrier_commit=OUTCOME_COMMIT,checked_carrier_readback=OUTCOME_READBACK,checked_carrier_object=binding,
 accepted_carrier_stages_allowed=0)
put('PRELAUNCH_AUTHORITY.template.json',template)
preparation={'schema':1,'status':'DISABLED_CONSUMER_ONLY_THREE_STAGE_RETRY','source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,
 'source_root':SOURCE_ROOT,'source_readback_root':SOURCE_ROOT+'-readback','task':claim['task'],
 'source_review_commit':REVIEW_COMMIT,'source_review_readback':REVIEW_READBACK,'targets':[consumer],'planned_stages':3,
 'checked_inputs':63,'standard_objects':1471,'runtime_components':5,'current_sources':2,'limits':template['limits'],
 'carrier':inputs['accepted_carrier_component'],'consumer_source_changed_only_in_two_internal_proof_fragments':True,
 'all11_headers_and_full_literal_audit_unchanged':True,'same_actual51_and_guards':True,
 'prior_full_history_lower_bound_seconds':h['prior_full_history_lower_bound_seconds'],'prior_comparable_native_seconds':h['prior_comparable_native_seconds'],
 'historical_first_wrapper_overhead':'UNKNOWN','earlier_carrier_timeout_cause':'UNESTABLISHED',
 'original153_separate_ledger':h['original153_separate_ledger'],'cost_reset':False,
 'diagnostic_object_used':False,'accepted_parent_reruns':0,'native_enabled':False,'native_calls':0,'historical_suites_rerun':0,
 'new_current_control_review_pending':True,'new_root_authority_pending':True,'P196':'UNDECIDED'}
put('PREPARATION_SCOPE.json',preparation)
put('ACTIVATION_REQUIREMENTS.json',{'schema':1,'status':'DISABLED_PENDING_ROOT_REVIEW_AND_AUTHORITY',
 'approved_preparation_commit':'Must be the existing immutable disabled preparation commit; never the later commit containing its own authority bytes.',
 'current_control_receipt':{'file':'ROOT_CURRENT_CONTROL_REVIEW.json','required_status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','required_field':'approved_preparation_commit'},
 'authority':'Root only; current same task/fence, native_enabled true, three processes, exact source/review/carrier and limits.',
 'enabled_publication':'Whole-read the enabled authority/control/runner/input/history/source-review/carrier-reuse files. Install external PRELAUNCH_PUBLICATION.json after that readback; record its final commit in ACTIVATION_CONSUMED.',
 'required_publication_pins':['runner','inputs','authority','history','source_review','source_review_binding','root_control_review','checked_carrier_reuse'],
 'one_attempt_only':True,'stop_on_first_failure':True,'carrier_stage_repetition':False})
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'];target=inputs['targets'][0]
plan=[]
for kind,command,queries in [
 ('compile',[str(runtime/'lean4/bin/lean'),*flags,'-o',str(R/'objects'/(consumer+'.olean')),inputs['sources']['consumer_source']['relative_path']],target['source_queries']),
 ('official_replay',[str(runtime/'checker/.lake/build/bin/lean4checker'),consumer],[]),
 ('literal_audit',[str(runtime/'lean4/bin/lean'),*flags,inputs['sources']['consumer_audit']['relative_path']],target['audit_queries'])]:
 plan.append({'index':len(plan)+1,'module':consumer,'stage':kind,'command':command,'cwd':str(R/'source'),'expected_queries':queries,'limits':template['limits']})
put('STAGE_PLAN.json',{'schema':1,'status':'DISABLED_PLAN_ONLY','stages':plan,'search_path':inputs['search_path'],'stop_on_first_failure':True,'native_calls':0})
checks=[]
def check(name,ok,observed=None):
 checks.append({'name':name,'pass':bool(ok),'observed':observed});assert ok,name
check('runner whole inverse',recovered==old_text,len(operations))
check('unchanged execution cleanup and accounting engine',text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):])
check('current runner syntax valid',isinstance(ast.parse(text),ast.Module))
check('whole input-map inverse',back==baseline_inputs)
check('same63 physical inodes',len(restored)==63 and all(x['same_device_inode'] for x in restored))
check('no stray object',{str(p.relative_to(R/'objects')) for p in (R/'objects').rglob('*.olean')}=={x['relative_path'] for x in inputs['objects']})
check('original62 same ordered identities',[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in inputs['objects'][:62]]==[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in baseline_inputs['objects']])
check('exact canonical carrier binding',binding==component['object'] and inputs['objects'][-1]['binding']==binding)
check('carrier three exact accepted stages',[x['stage'] for x in reuse['stages']]==['compile','official_replay','literal_audit'] and all(x['returncode']==0 and x['timed_out'] is False and x['object']==binding for x in reuse['stages']))
check('consumer failure retained',closed['stages'][3]['returncode']==1 and closed['stages'][3]['object'] is None and closed['stages'][3]['timed_out'] is False)
check('runtime map exact',inputs['runtime_and_standard']==baseline_inputs['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('consumer target and queries exact',inputs['targets']==[baseline_inputs['targets'][1]])
check('source root commit readback exact',inputs['source_root']==SOURCE_ROOT and inputs['source_readback_root']==SOURCE_ROOT+'-readback' and inputs['source_commit']==SOURCE_COMMIT and inputs['source_readback']==SOURCE_READBACK)
check('review source and audit physical bindings',all(inputs['sources'][k]['binding']=={f:review[t][f] for f in ['bytes','sha256','git_blob_sha1','mode']} for k,t in [('consumer_source','source'),('consumer_audit','audit')]))
check('unchanged full literal audit',inputs['sources']['consumer_audit']['binding']==baseline_inputs['sources']['consumer_audit']['binding'])
check('no diagnostic object',h['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']})
check('no failed consumer object',consumer not in {x['module'] for x in inputs['objects']})
check('current task exact',json.loads((R/'ACTUAL_NATIVE_CLAIM.json').read_text())==claim and claim['task']['fence']==1)
check('source review current and genuine',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['source_changes_requested']==0 and review['compiled'] is False)
check('checked carrier approved by source reviewer',review['accepted_carrier_component']==OUTCOME_COMMIT and review['accepted_carrier_replay_repetition_allowed'] is False)
check('only consumer three stages',len(plan)==3 and {x['module'] for x in plan}=={consumer} and [x['stage'] for x in plan]==['compile','official_replay','literal_audit'])
check('resource bounds unchanged',template['limits']==json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text())['limits'])
check('all disabled',template['native_enabled'] is False and template['root_review_complete'] is False and template['approved_preparation_commit'] is None)
check('new wrapper history539 exact',h['prior_full_history_lower_bound_seconds']=='539.00140347399588')
check('new native history344 exact',h['prior_comparable_native_seconds']=='344.15344160399588')
check('correct wrapper cost addition',Decimal('461.43861843599588')+Decimal(closed['current_full_wrapper_seconds'])==Decimal(h['prior_full_history_lower_bound_seconds']))
check('correct native cost addition',Decimal('299.13194506099588')+Decimal(closed['current_comparable_native_seconds'])==Decimal(h['prior_comparable_native_seconds']))
check('all previous records retained',h['last_failed_carrier']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['last_failed_carrier'] and h['last_carrier_diagnostic']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['last_carrier_diagnostic'])
check('unknown earliest overhead preserved',h['historical_first_wrapper_overhead']=='UNKNOWN')
check('separate original153 ledger exact',h['original153_separate_ledger']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['original153_separate_ledger'])
check('no cost reset',h['cost_reset'] is False)
for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','objects/LowerFirstExitCarryPorts.olean']:
 check('not authorized or run '+n,not (R/n).exists())
put('CURRENT_RETRY_DATA.json',{'schema':1,'status':'PASS_DISABLED_CONSUMER_RETRY_BINDINGS','checks':checks,'passed':len(checks),'failed':0,'old_suites_rerun':0,'runner_calls':0,'native_calls':0})
(R/'README.md').write_text('''# Disabled FirstExit scalar-repair consumer retry

The exact canonical ExistingNeutralBandRunSupplier component completed compilation, official replay and the complete literal audit in the closed97222 attempt. Its847456-byte object is restored read-only by an exact hardlink and is a required checked input. No carrier stage is repeated. The failed FirstExit elaboration remains rejected, with its complete log, report, source correction and historical costs preserved.

The only proposed target is the reviewed two-join correction of LowerFirstExitCarryPorts: compile, same-object official replay, complete unchanged literal audit. All11 theorem headers, the actual51 interface, every guard and the complete conclusion remain exact. The63 checked inputs and1476 runtime/standard rows are checked before and after every stage. CPU0,60-second wall/CPU,8GiB address space and64MiB stack/log limits, stop-on-first-failure, cleanup and full-wrapper charging remain unchanged.

Lower full-history lower bound539.00140347399588 and comparable native344.15344160399588 are retained. Earliest wrapper overhead is UNKNOWN; earlier carrier timeout cause remains UNESTABLISHED. Original153 accounting remains separate. This is a disabled preparation requiring current Root controls, a fresh unexpired authority and complete enabled-prelaunch readback. No native process or historical suite ran during preparation.
''')
names=sorted(str(x.relative_to(R)) for x in R.rglob('*') if x.is_file() and not x.is_relative_to(PACKET) and not x.is_relative_to(R/'objects') and x.name!='PUBLICATION_BUNDLE.json')
for name in names:transfer(R/name,'packet/'+name)
files={n:(PACKET/n).read_text() for n in names};rows=[{'path':n,**pin(PACKET/n)} for n in names]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':'DISABLED_READY_FOR_REVIEW','files':len(rows),'current_checks':len(checks),'runner_operations':len(operations),'runner':pin(R/'verify_three_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'native_calls':0}))
