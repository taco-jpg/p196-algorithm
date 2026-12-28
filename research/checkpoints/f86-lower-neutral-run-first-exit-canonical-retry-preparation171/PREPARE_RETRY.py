from pathlib import Path
import ast,hashlib,json,os,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
OLD=Path('/workspace/scratch/uniform-lower-carrier-first-exit-native-preparation-0001')
D=Path('/workspace/scratch/uniform-neutral-run-carrier-diagnostic-preparation170')
DR=Path('/workspace/scratch/uniform-neutral-run-carrier-diagnostic-result171')
FAIL=Path('/workspace/scratch/uniform-lower-neutral-run-carrier-timeout170')
CLAIMS=Path('/workspace/scratch/root468-claims-current171.json')
def pin(p):
 b=Path(p).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,d):
 p=R/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2)+'\n')
def copy(src,n):
 p=R/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,p);assert p.read_bytes()==Path(src).read_bytes()
claims=json.loads(CLAIMS.read_text());claim=claims['root166_lower_matched_ports_claim']
assert claim['task']['agentNumber']==468 and claim['task']['fence']==1
assert claim['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports'
assert claim['task']['status']=='active' and claim['task']['resultEventId'] is None
put('ACTUAL_NATIVE_CLAIM.json',claim)
put('CLAIM_SNAPSHOT_BINDING.json',{'schema':1,'source_path':str(CLAIMS),'binding':pin(CLAIMS),'key':'root166_lower_matched_ports_claim','exact_selected_value':claim,'qualification':'Root-supplied issuance snapshot only. Root retains live renewal and current native authorization.'})
inputs=json.loads((OLD/'INPUT_BINDINGS.json').read_text());baseline_inputs=json.loads((OLD/'INPUT_BINDINGS.json').read_text())
restored=[]
for x in inputs['objects']:
 old=Path(x['path']);new=R/'objects'/x['relative_path'];new.parent.mkdir(parents=True,exist_ok=True)
 assert not new.exists();os.link(old,new)
 assert (new.stat().st_dev,new.stat().st_ino)==(old.stat().st_dev,old.stat().st_ino)
 assert new.stat().st_size==x['binding']['bytes'] and new.stat().st_mode&0o777==x['permissions']
 x['path']=str(new);x['restoration_source']=str(old)
 restored.append({'module':x['module'],'source':str(old),'path':str(new),'binding':x['binding'],'same_device_inode':True})
for key,x in inputs['sources'].items():
 old=Path(x['path']);copy(old,'source/'+x['relative_path']);x['path']=str(R/'source'/x['relative_path'])
 assert pin(x['path'])==x['binding']
inputs['status']='DISABLED_CANONICAL_CARRIER_FIRST_EXIT_RETRY'
inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
inputs['diagnostic_object_used']=False
put('INPUT_BINDINGS.json',inputs)
put('INPUT_RESTORATION.json',{'schema':1,'objects':restored,'exact62_hardlinks':True,'runtime_map_changed':False,'diagnostic_object_used':False,'content_rehashes_in_preparation':0,'qualification':'Same physical input inodes as the closed first attempt and diagnostic. Full byte/mode checks remain in the reviewed runtime engine.'})
back=json.loads(json.dumps(inputs));back['status']=baseline_inputs['status'];back.pop('diagnostic_object_used')
for x,old in zip(back['objects'],baseline_inputs['objects']):
 x['path']=old['path'];x['restoration_source']=old['restoration_source']
for key,x in back['sources'].items():x['path']=baseline_inputs['sources'][key]['path']
back['search_path']['LEAN_PATH']=baseline_inputs['search_path']['LEAN_PATH']
assert back==baseline_inputs
put('INPUT_MAP_EXACT_DELTA.json',{'schema':1,'baseline_path':str(OLD/'INPUT_BINDINGS.json'),'baseline':pin(OLD/'INPUT_BINDINGS.json'),'current':pin(R/'INPUT_BINDINGS.json'),
 'changes':['status','62 object paths and restoration_source pointers','4 source paths','LEAN_PATH owned object directory','diagnostic_object_used=false'],
 'whole_structural_inverse_exact':True,'object_order_bindings_modules_modes_exact':True,'targets_queries_runtime_imports_source_pins_exact':True})
report=json.loads((D/'DIAGNOSTIC_RESULT.json').read_text())
assert report['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' and report['returncode']==0
assert report['last_marker']['index']==27 and report['diagnostic_object_acceptance'] is False
h=json.loads((D/'PRIOR_ATTEMPT_HISTORY.json').read_text())
h['historical_previous_scope']=h['scope'];h['scope']='Lower carry-ports history; canonical carrier then FirstExit retry, six stages.'
h['prior_native_attempts']+=1
h['prior_full_history_lower_bound_seconds']=report['full_history_cost_lower_bound_seconds']
h['prior_comparable_native_seconds']=report['cumulative_comparable_native_stage_seconds']
h['last_carrier_diagnostic']={'commit':'1f6f602f927aac61789fda12b15fd3eb795e9634','readback':'fc9e0b182ac1e1777fca243b556c8503e917feb2','session':60319,
 'status':report['status'],'report_binding':pin(D/'DIAGNOSTIC_RESULT.json'),'effective_source':report['effective_source'],
 'object':report['diagnostic_object'],'admitted':False,'native_interval_seconds':report['current_native_interval_seconds'],
 'full_wrapper_seconds':report['current_full_wrapper_charge_seconds'],'last_marker':report['last_marker'],
 'prior_full_history_lower_bound_seconds':'447.78576110099588','prior_comparable_native_seconds':'295.73671175799588',
 'earlier_timeout_cause':'UNESTABLISHED','replay_executed':False,'audit_executed':False}
put('PRIOR_ATTEMPT_HISTORY.json',h)
old=(OLD/'verify_six_stages.py').read_text();text=old;ops=[]
def replace(a,b,label):
 global text
 assert text.count(a)==1,label;text=text.replace(a,b,1);ops.append({'label':label,'old':a,'new':b,'count':1})
replace("Decimal('358.00835215599588')","Decimal('461.43861843599588')",'preserved full lower-history charge')
replace("Decimal('235.68781026199588')","Decimal('299.13194506099588')",'preserved comparable native charge')
anchor="assert history['historical_first_wrapper_overhead']=='UNKNOWN' and history['diagnostic_object_admitted'] is False\n"
guard=anchor+"""assert history['last_failed_carrier']['commit']=='761f29073f504a42be8048df406016441840c124'
assert history['last_carrier_diagnostic']['commit']=='1f6f602f927aac61789fda12b15fd3eb795e9634'
assert history['last_carrier_diagnostic']['admitted'] is False
assert history['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']}
assert not {'ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts'} & {x['module'] for x in inputs['objects']}
"""
replace(anchor,guard,'closed two-attempt joins and explicit diagnostic-object exclusion')
recovered=text
for op in reversed(ops):
 assert recovered.count(op['new'])==1;recovered=recovered.replace(op['new'],op['old'],1)
assert recovered==old;ast.parse(text)
(R/'verify_six_stages.py').write_text(text)
put('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline':pin(OLD/'verify_six_stages.py'),'current':pin(R/'verify_six_stages.py'),'operations':ops,'whole_inverse_exact':True,
 'stage_engine_unchanged':text[text.index('precheck=check_static()'):]==old[old.index('precheck=check_static()'):],'native_calls':0})
for name in ['SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json','ACTIVATION_REQUIREMENTS.json']:
 copy(OLD/name,name)
copy(OLD/'packet/reference/SOURCE_REVIEW_READBACK.json','reference/SOURCE_REVIEW_READBACK.json')
copy(OLD/'verify_six_stages.py','reference/BASELINE_SIX_STAGE_RUNNER.py')
copy(OLD/'LEAN_VERIFICATION.json','reference/CLOSED_CARRIER_TIMEOUT_REPORT.json')
copy(FAIL/'PUBLICATION_COMPLETE.json','reference/CLOSED_CARRIER_TIMEOUT_PUBLICATION.json')
copy(D/'DIAGNOSTIC_RESULT.json','reference/CLOSED_CARRIER_DIAGNOSTIC_REPORT.json')
copy(DR/'PUBLICATION_COMPLETE.json','reference/CLOSED_CARRIER_DIAGNOSTIC_PUBLICATION.json')
copy(DR/'readback/SOURCE_READBACK.json','reference/CLOSED_CARRIER_DIAGNOSTIC_READBACK.json')
template=json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text());template['task']=claim['task']
template['prior_consumed_seconds']=h['prior_full_history_lower_bound_seconds']
template['prior_comparable_native_seconds']=h['prior_comparable_native_seconds']
template['diagnostic_object_admission']=False;template['accepted_parent_reruns_allowed']=0
template['stop_on_first_failure']=True;template['one_attempt_only']=True
put('PRELAUNCH_AUTHORITY.template.json',template)
scope={'schema':1,'status':'DISABLED_CANONICAL_SIX_STAGE_RETRY','source_commit':inputs['source_commit'],'source_root':inputs['source_root'],
 'source_readback':inputs['source_readback'],'source_readback_root':inputs['source_readback_root'],
 'task':claim['task'],'claim_qualification':'Saved Root issuance; live renewal and native authorization remain Root-owned.',
 'source_review_commit':'cf9148d12db4016d14885a8ee3d8c13bfd43d73f','source_review_readback':'71faa36af9430f76d4d023f5f9e72ee3a963430c',
 'targets':['ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts'],'planned_stages':6,
 'canonical_sources_and_literal_audits_unchanged':True,'accepted_objects':62,'standard_objects':1471,'runtime_components':5,
 'limits':template['limits'],'diagnostic_object_used':False,'diagnostic_object_admission':False,
 'prior_timeout_preserved':'761f29073f504a42be8048df406016441840c124','prior_diagnostic_preserved':'1f6f602f927aac61789fda12b15fd3eb795e9634',
 'prior_full_history_lower_bound_seconds':h['prior_full_history_lower_bound_seconds'],'prior_comparable_native_seconds':h['prior_comparable_native_seconds'],
 'historical_first_wrapper_overhead':'UNKNOWN','earlier_timeout_cause':'UNESTABLISHED',
 'original153_separate_ledger':h['original153_separate_ledger'],'cost_reset':False,
 'native_enabled':False,'current_native_calls':0,'accepted_parent_reruns':0,'historical_suites_rerun':0,
 'new_control_review_pending':True,'new_root_authority_pending':True,'P196':'UNDECIDED'}
put('PREPARATION_SCOPE.json',scope)
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
plan=[]
for index,t in enumerate(inputs['targets']):
 module=t['module'];offset=index*3
 for step,command,queries in [
  ('compile',[str(runtime/'lean4/bin/lean'),*flags,'-o',str(R/'objects'/(module+'.olean')),inputs['sources'][t['source_key']]['relative_path']],t['source_queries']),
  ('official_replay',[str(runtime/'checker/.lake/build/bin/lean4checker'),module],[]),
  ('literal_audit',[str(runtime/'lean4/bin/lean'),*flags,inputs['sources'][t['audit_key']]['relative_path']],t['audit_queries'])]:
  plan.append({'index':len(plan)+1,'module':module,'stage':step,'command':command,'cwd':str(R/'source'),'expected_queries':queries,'limits':template['limits']})
put('STAGE_PLAN.json',{'schema':1,'status':'DISABLED_PLAN_ONLY','stages':plan,'search_path':inputs['search_path'],'stop_on_first_failure':True,'native_calls':0})
records=[]
def check(name,ok,observed=None):
 records.append({'name':name,'pass':bool(ok),'observed':observed});assert ok,name
check('whole three-operation runner inverse',recovered==old,{'operations':len(ops)})
check('stage engine unchanged',text[text.index('precheck=check_static()'):]==old[old.index('precheck=check_static()'):])
check('runtime interface unchanged',text[:text.index("assert authority['native_enabled']")]==old[:old.index("assert authority['native_enabled']")])
check('current runner syntax valid',isinstance(ast.parse(text),ast.Module))
check('exact current source provenance',inputs['source_commit']=='af6ce8dbc8074e0455e6579456b75ba4029dfbc5' and inputs['source_readback']=='67f41d82eca3c8cc84359d85ed5b0e07ba58e03b' and inputs['source_root']=='research/checkpoints/f86-existing-neutral-run-import-adaptation-source' and inputs['source_readback_root']==inputs['source_root']+'-readback')
check('whole input-map inverse',back==baseline_inputs)
check('same62 physical inodes',len(restored)==62 and all(x['same_device_inode'] for x in restored))
check('no stray input objects',{str(x.relative_to(R/'objects')) for x in (R/'objects').rglob('*.olean')}=={x['relative_path'] for x in inputs['objects']})
check('same complete runtime map',inputs['runtime_and_standard']==baseline_inputs['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('same target import and query contracts',inputs['targets']==baseline_inputs['targets'] and inputs['explicit_imports']==baseline_inputs['explicit_imports'] and inputs['explicit_project_imports']==inputs['explicit_imports'])
check('diagnostic hash absent from inputs',report['diagnostic_object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']})
check('new targets absent from inputs',not {'ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts'} & {x['module'] for x in inputs['objects']})
for key,x in inputs['sources'].items():
 check('exact canonical source '+key,pin(x['path'])==baseline_inputs['sources'][key]['binding'])
check('no diagnostic markers in canonical files',all('CARRIER_DIAGNOSTIC_PROGRESS_170.txt' not in Path(x['path']).read_text() for x in inputs['sources'].values()))
check('current exact task snapshot',json.loads((R/'ACTUAL_NATIVE_CLAIM.json').read_text())==claim)
check('task fence matches runner',claim['task']['fence']==1 and text.count("['fence']==1")==2)
check('genuine source approval unchanged',(R/'SOURCE_REVIEW.json').read_bytes()==(OLD/'SOURCE_REVIEW.json').read_bytes() and (R/'SOURCE_REVIEW_BINDING.json').read_bytes()==(OLD/'SOURCE_REVIEW_BINDING.json').read_bytes())
check('new authority disabled',template['native_enabled'] is False and template['approved_preparation_commit'] is None and template['root_review_complete'] is False)
check('all6 stages planned',len(plan)==6 and [x['stage'] for x in plan]==['compile','official_replay','literal_audit']*2)
check('exact same resource limits',all(x['limits']==json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text())['limits'] for x in plan))
check('unchanged no-parent-replay scope',scope['accepted_parent_reruns']==0)
check('lower full history461 exact',h['prior_full_history_lower_bound_seconds']=='461.43861843599588')
check('lower comparable history299 exact',h['prior_comparable_native_seconds']=='299.13194506099588')
check('both actual sessions preserved',h['last_failed_carrier']['session']==41603 and h['last_carrier_diagnostic']['session']==60319)
check('old timeout cause unknown',h['last_carrier_diagnostic']['earlier_timeout_cause']=='UNESTABLISHED')
check('earliest overhead remains unknown',h['historical_first_wrapper_overhead']=='UNKNOWN')
check('original153 ledger exact and separate',h['original153_separate_ledger']==json.loads((D/'PRIOR_ATTEMPT_HISTORY.json').read_text())['original153_separate_ledger'])
check('no cost reset',h['cost_reset'] is False)
for name in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json','objects/ExistingNeutralBandRunSupplier.olean','objects/LowerFirstExitCarryPorts.olean']:
 check('not yet present '+name,not(R/name).exists())
put('CURRENT_RETRY_DATA.json',{'schema':1,'status':'PASS_DISABLED_RETRY_BINDINGS','checks':records,'passed':len(records),'failed':0,'old_suites_rerun':0,'runner_calls':0,'native_calls':0})
(R/'README.md').write_text('''# Disabled canonical carrier and FirstExit retry

The canonical carrier source, its full literal audit, the FirstExit consumer, and its full literal audit are unchanged. The original 62 accepted objects and 1,476 runtime/standard rows are reused exactly. The marked diagnostic object is explicitly excluded from all inputs and remains unadmitted.

The single proposed sequence is carrier compile, official replay, literal audit; then consumer compile, official replay, literal audit. Every stage retains CPU0, 60-second wall/CPU, 8GiB memory and 64MiB stack/log limits. The existing reviewed stage engine, cleanup, full-wrapper accounting, input postchecks, exact replay-log rule and complete axiom-log validation are unchanged. Only the two cumulative-history constants and the closed-attempt/object-exclusion guards change.

Both closed attempts remain preserved: the canonical timeout at session41603 and the complete marked diagnostic at session60319. Prior lower full-cost lower bound461.43861843599588 and comparable native299.13194506099588 are not reset; earliest wrapper overhead remains unknown. Original153 accounting is separate and unchanged. The earlier timeout's cause is unestablished.

This preparation is disabled. The existing source review remains applicable; Root must complete a current control review and issue a separate unexpired grant with a fully read-back enabled prelaunch before any execution. No native process or historical suite was run during preparation.
''')
names=sorted(str(x.relative_to(R)) for x in R.rglob('*') if x.is_file() and not x.is_relative_to(P) and not x.is_relative_to(R/'objects') and x.name!='PUBLICATION_BUNDLE.json')
for name in names:copy(R/name,'packet/'+name)
files={n:(P/n).read_text() for n in names};rows=[dict(path=n,**pin(P/n)) for n in names]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps(dict(files=files,rows=rows),indent=2)+'\n')
print(json.dumps({'status':'DISABLED_READY_FOR_REVIEW','files':len(rows),'current_checks':len(records),'runner':pin(R/'verify_six_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'native_calls':0}))
