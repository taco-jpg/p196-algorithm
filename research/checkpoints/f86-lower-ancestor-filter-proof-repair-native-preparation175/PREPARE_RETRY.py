from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,re,shutil
R=Path(__file__).resolve().parent;PK=R/'packet'
OLD=Path('/workspace/scratch/uniform-lower-ancestor-filter-native-preparation173')
SOURCE=Path('/workspace/scratch/uniform-lower-ancestor-filter-scalar-repair174')
FAILED=Path('/workspace/scratch/uniform-lower-ancestor-filter-first-failure174')
CLAIMS=Path('/workspace/scratch/root468-claims-current175.json')
MODULE='LowerLongExitAncestorFilter'
SOURCE_COMMIT='52042a889d0adf5d7d2955828878dc9db5690e4d'
SOURCE_READBACK='8c8aa407d31bbdc3551bf6a752c6858ccff80f40'
SOURCE_ROOT='research/checkpoints/f86-lower-ancestor-filter-scalar-normalization-source174'
REVIEW_COMMIT='77c6bbb11c641b546ecae3805bae434343f09dbd'
REVIEW_READBACK='fc742042034945a699f8031ba44cf8b0de9f123a'
REVIEW_ROOT='research/checkpoints/f86-ancestor-filter-proof-repair-root-review175'
FAILED_COMMIT='436a37b74dd05ede0d3ec6649caedad14baf05e8'
FAILED_READBACK='83d282e65145c2a215a0f501adcdf3b6d2baa093'
def pin(path):
 p=Path(path);size=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':size,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def put(name,body):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(body,indent=2)+'\n' if not isinstance(body,str) else body)
def transfer(path,name):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,p);assert pin(path)==pin(p);return pin(p)
snapshot=json.loads(CLAIMS.read_text())['root166_lower_matched_ports_claim']['task']
put('ACTUAL_NATIVE_CLAIM.json',snapshot)
put('CLAIM_SNAPSHOT_BINDING.json',{'schema':1,'source_file':str(CLAIMS),'source_file_binding':pin(CLAIMS),'key':'root166_lower_matched_ports_claim.task','snapshot':snapshot,'qualification':'Frozen current Root task snapshot only; actual unexpired Root authority remains required at every launch.'})
baseline=json.loads((OLD/'INPUT_BINDINGS.json').read_text());inputs=copy.deepcopy(baseline)
source_publication=json.loads((SOURCE/'PUBLICATION_COMPLETE.json').read_text())
metadata=json.loads((SOURCE/'packet/SCOPE_AND_PROVENANCE.json').read_text())
review=json.loads((R/'SOURCE_REVIEW.json').read_text());review_rb=json.loads((R/'reference/GENUINE_SOURCE_REVIEW_READBACK.json').read_text())
failure=json.loads((FAILED/'packet/LEAN_VERIFICATION.json').read_text())
assert pin(OLD/'INPUT_BINDINGS.json')==failure['input_bindings']
inputs.update(source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,source_root=SOURCE_ROOT,source_readback_root=SOURCE_ROOT+'-readback')
restored=[]
for row in inputs['objects']:
 original=Path(row['path']);dest=R/'objects'/row['relative_path'];dest.parent.mkdir(parents=True,exist_ok=True)
 assert pin(original)==row['binding'] and original.stat().st_mode&0o777==row['permissions']
 if not dest.exists():os.link(original,dest)
 assert pin(dest)==row['binding'] and dest.stat().st_mode&0o777==row['permissions']
 same=(original.stat().st_dev,original.stat().st_ino)==(dest.stat().st_dev,dest.stat().st_ino)
 assert same
 row['restoration_source']=str(original);row['path']=str(dest)
 restored.append({'module':row['module'],'from':str(original),'to':str(dest),'binding':row['binding'],'permissions':row['permissions'],'same_device_inode':same})
for key,row in inputs['sources'].items():
 immutable=SOURCE/'packet'/row['relative_path'];dest=R/'source'/row['relative_path']
 transfer(immutable,'source/'+row['relative_path']);row['path']=str(dest);row['binding']=pin(dest);row['permissions']=dest.stat().st_mode&0o777
inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
put('INPUT_BINDINGS.json',inputs);put('INPUT_RESTORATION.json',{'schema':1,'objects':restored,'accepted_objects':65,'copied_objects':0,'hardlinked_objects':65,'no_new_provider_acquisition':True})
changed=[k for k in baseline if baseline[k]!=inputs[k]]
back=copy.deepcopy(inputs)
for key in changed:back[key]=copy.deepcopy(baseline[key])
assert back==baseline
put('INPUT_MAP_EXACT_DELTA.json',{'schema':1,'baseline_binding':pin(OLD/'INPUT_BINDINGS.json'),'current_binding':pin(R/'INPUT_BINDINGS.json'),'changed_top_level_keys':changed,'operations':[{'key':k,'before':baseline[k],'after':inputs[k]} for k in changed],'whole_inverse_exact':True,'all65_module_object_bindings_exact':True,'runtime1476_map_exact':True,'target_queries_and_imports_exact':True,'only_new_source_proof_bytes':True,'audit_bytes_unchanged':True})
h=copy.deepcopy(json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text()))
h['historical_previous_scope']=h['scope']
h['scope']='Lower carry-ports history; exact AncestorFilter proof-only repair retry, accepted carrier/FirstExit/LongExit stages never repeated.'
h['prior_native_attempts']+=1
h['prior_full_history_lower_bound_seconds']=failure['full_history_cost_lower_bound_seconds']
h['prior_comparable_native_seconds']=failure['comparable_native_history_seconds']
h['last_failed_ancestor_filter']={'commit':FAILED_COMMIT,'readback':FAILED_READBACK,'session':70543,'status':failure['status'],'source_commit':failure['source_commit'],'report_binding':pin(FAILED/'packet/LEAN_VERIFICATION.json'),'full_wrapper_seconds':failure['current_full_wrapper_seconds'],'comparable_native_seconds':failure['current_comparable_native_seconds'],'stage':failure['stages'][0],'generated_objects':failure['generated_objects'],'replay_started':False,'audit_started':False,'failed_sorryAx_rejected':True,'actual_concrete_failure':'Four proof/elaboration errors; no mathematical counterexample inferred.'}
put('PRIOR_ATTEMPT_HISTORY.json',h)
old_text=(OLD/'verify_three_stages.py').read_text();text=old_text;operations=[]
def replace(label,before,after):
 global text
 assert text.count(before)==1,(label,text.count(before))
 text=text.replace(before,after);operations.append({'label':label,'before':before,'after':after,'count':1})
replace('current exact source commit',"'a09232d5f98a9f3ec971481a1be2bdb08615abf1'","'"+SOURCE_COMMIT+"'")
replace('current exact source readback',"'cba2ece5ef554346bfdfbadf1449ccb343e09447'","'"+SOURCE_READBACK+"'")
replace('current exact source root',"'research/checkpoints/f86-lower-long-exit-ancestor-filter-source170'","'"+SOURCE_ROOT+"'")
replace('current genuine repair review',"'af9a9eee395311df027d715a509e2a1a905149d9'","'"+REVIEW_COMMIT+"'")
replace('current genuine repair readback',"'e05cc648ee574b6919738bb9fb8ce1d31c9f3ef1'","'"+REVIEW_READBACK+"'")
replace('actual Root source-review schema',"assert source_review['source_changes_requested']==[] and source_review['compiled'] is False","assert source_review['source_changes_requested']==[] and source_review['native_runs']==0\nassert source_review['whole_five_group_inverse'] is True and source_review['original_headers']==11\nassert source_review['actual51_body_unchanged'] is True and source_review['audit_unchanged'] is True")
replace('pin exact preserved failed report', "('checked_long_exit_reuse','CHECKED_LONG_EXIT_REUSE.json')]:","('checked_long_exit_reuse','CHECKED_LONG_EXIT_REUSE.json'),\n                    ('failed_ancestor_report','reference/FAILED_ANCESTOR_NATIVE_REPORT.json')]:")
replace('current complete costs',"assert prior==Decimal('763.23987527099588') and prior_native==Decimal('509.04536259299588') and history['cost_reset'] is False","assert prior==Decimal('832.00232754599588') and prior_native==Decimal('564.53848449399588') and history['cost_reset'] is False")
old_anchor="assert history['last_checked_long_exit']['object']==long_exit[0]['binding']\nprecheck=check_static()"
new_anchor="""assert history['last_checked_long_exit']['object']==long_exit[0]['binding']
failed_ancestor=json.loads((root/'reference/FAILED_ANCESTOR_NATIVE_REPORT.json').read_text())
assert history['last_failed_ancestor_filter']['commit']=='436a37b74dd05ede0d3ec6649caedad14baf05e8'
assert history['last_failed_ancestor_filter']['readback']=='83d282e65145c2a215a0f501adcdf3b6d2baa093'
assert history['last_failed_ancestor_filter']['report_binding']==pin(root/'reference/FAILED_ANCESTOR_NATIVE_REPORT.json')
assert failed_ancestor['status']=='FAILED' and failed_ancestor['generated_objects']=={}
assert failed_ancestor['source_commit']=='a09232d5f98a9f3ec971481a1be2bdb08615abf1'
assert failed_ancestor['native_processes_started']==1 and len(failed_ancestor['stages'])==1
failed_stage=failed_ancestor['stages'][0]
assert failed_stage['stage']=='compile' and failed_stage['returncode']==1 and failed_stage['timed_out'] is False and failed_stage['object'] is None
assert failed_ancestor['full_history_cost_lower_bound_seconds']==str(prior)
assert failed_ancestor['comparable_native_history_seconds']==str(prior_native)
assert source_review['failed_attempt']['commit']==history['last_failed_ancestor_filter']['commit']
assert source_review['prior_failure_full_seconds']==str(prior) and source_review['prior_failure_native_seconds']==str(prior_native)
precheck=check_static()"""
replace('exact failed-attempt and full-cost binding',old_anchor,new_anchor)
inverse=text
for op in reversed(operations):
 assert inverse.count(op['after'])==1,op['label']
 inverse=inverse.replace(op['after'],op['before'])
assert inverse==old_text
put('verify_three_stages.py',text)
transfer(OLD/'verify_three_stages.py','reference/BASELINE_THREE_STAGE_RUNNER.py')
put('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline_candidate':'4399ae9a0eefb33d5d7eddf2c9bea4f1482a594b','baseline_readback':'427937b4d42543cb411cafda6d082d7f33e5fc98','baseline':pin(OLD/'verify_three_stages.py'),'current':pin(R/'verify_three_stages.py'),'operations':operations,'whole_inverse_exact':True,'execution_and_cleanup_engine_exact':text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):],'native_calls':0})
for name in ['CHECKED_CARRIER_REUSE.json','CHECKED_FIRST_EXIT_REUSE.json','CHECKED_LONG_EXIT_REUSE.json']:
 transfer(OLD/name,name)
for name,path in {
 'SOURCE_READBACK.json':SOURCE/'readback/SOURCE_READBACK.json',
 'SOURCE_PUBLICATION_COMPLETE.json':SOURCE/'PUBLICATION_COMPLETE.json',
 'SOURCE_CORRECTION.json':SOURCE/'packet/EXACT_SOURCE_CORRECTION.json',
 'SOURCE_SCOPE.json':SOURCE/'packet/SCOPE_AND_PROVENANCE.json',
 'FAILED_ANCESTOR_NATIVE_REPORT.json':FAILED/'packet/LEAN_VERIFICATION.json',
 'FAILED_ANCESTOR_COMPILE.log':FAILED/'packet/01_compile.log',
 'FAILED_ANCESTOR_RESOURCE.json':FAILED/'packet/01_compile.resource.json',
 'FAILED_ANCESTOR_READBACK.json':FAILED/'readback/SOURCE_READBACK.json',
 'BASELINE_INPUT_BINDINGS.json':OLD/'INPUT_BINDINGS.json',
 'BASELINE_HISTORY.json':OLD/'PRIOR_ATTEMPT_HISTORY.json'}.items():transfer(path,'reference/'+name)
put('SOURCE_REVIEW_BINDING.json',{'schema':1,'review_commit':REVIEW_COMMIT,'review_readback':REVIEW_READBACK,'review_root':REVIEW_ROOT,'review_file':'SOURCE_REVIEW.json','review_binding':pin(R/'SOURCE_REVIEW.json'),'readback_binding':pin(R/'reference/GENUINE_SOURCE_REVIEW_READBACK.json'),'actual_candidate':review['candidate'],'author_readback':review['author_readback'],'native_calls':0})
template=copy.deepcopy(json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text()))
template.update(task=snapshot,source_commit=SOURCE_COMMIT,source_readback=SOURCE_READBACK,source_review_commit=REVIEW_COMMIT,source_review_readback=REVIEW_READBACK,
 prior_consumed_seconds=h['prior_full_history_lower_bound_seconds'],prior_comparable_native_seconds=h['prior_comparable_native_seconds'],
 failed_ancestor_commit=FAILED_COMMIT,failed_ancestor_readback=FAILED_READBACK)
assert template['native_enabled'] is False and template['approved_preparation_commit'] is None and template['root_review_complete'] is False
put('PRELAUNCH_AUTHORITY.template.json',template)
requirements=json.loads((OLD/'ACTIVATION_REQUIREMENTS.json').read_text())
requirements['required_publication_pins'].append('failed_ancestor_report')
requirements['authority']='Root only; current same task/fence, native_enabled true, three processes, exact repaired source/current genuine review, closed failed report, unchanged65 inputs and limits.'
put('ACTIVATION_REQUIREMENTS.json',requirements)
prep={'schema':1,'status':'DISABLED_ANCESTOR_FILTER_PROOF_REPAIR_THREE_STAGE_RETRY','source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,
 'source_root':SOURCE_ROOT,'source_readback_root':SOURCE_ROOT+'-readback','task_snapshot':snapshot,
 'source_review_commit':REVIEW_COMMIT,'source_review_readback':REVIEW_READBACK,'targets':[MODULE],'planned_stages':3,'checked_inputs':65,
 'standard_objects':1471,'runtime_components':5,'source_files':2,'source_proof_only_five_group_repair':True,'literal_audit_unchanged':True,
 'public_arities':[31,30,32,51],'eight_returned_guards_and_same_j_base_run_retained':True,
 'checked_carrier':inputs['accepted_carrier_component'],'checked_first_exit':inputs['accepted_first_exit_component'],'checked_long_exit':inputs['accepted_long_exit_component'],
 'limits':template['limits'],'prior_full_history_lower_bound_seconds':h['prior_full_history_lower_bound_seconds'],'prior_comparable_native_seconds':h['prior_comparable_native_seconds'],
 'historical_first_wrapper_overhead':'UNKNOWN','all_prior_failures_retained':True,'original153_separate_ledger':h['original153_separate_ledger'],'cost_reset':False,
 'failed_ancestor_commit':FAILED_COMMIT,'failed_ancestor_readback':FAILED_READBACK,'native_enabled':False,'native_calls':0,
 'accepted_parent_stages_repeated':0,'old_suites_rerun':0,'new_current_controls_pending':True,'fresh_root_authority_pending':True,'P196':'UNDECIDED'}
put('PREPARATION_SCOPE.json',prep)
plan=copy.deepcopy(json.loads((OLD/'STAGE_PLAN.json').read_text()))
for row in plan['stages']:
 row['command']=[x.replace(str(OLD),str(R)) for x in row['command']];row['cwd']=str(R/'source')
plan['search_path']=inputs['search_path'];put('STAGE_PLAN.json',plan)
checks=[]
def check(name,ok,observed=None):
 checks.append({'name':name,'pass':bool(ok),'observed':observed});assert ok,name
check('whole runner inverse',inverse==old_text,len(operations))
check('whole execution cleanup cost engine exact',text[text.index('current_charge=Decimal(0)'):]==old_text[old_text.index('current_charge=Decimal(0)'):])
check('runner static syntax only',isinstance(ast.parse(text),ast.Module))
check('whole input-map inverse',back==baseline)
check('all65 physical hardlinks',len(restored)==65 and all(x['same_device_inode'] for x in restored))
check('all65 module identities preserved',[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in inputs['objects']]==[{k:v for k,v in x.items() if k not in ['path','restoration_source']} for x in baseline['objects']])
check('no stray object',{str(x.relative_to(R/'objects')) for x in (R/'objects').rglob('*.olean')}=={x['relative_path'] for x in inputs['objects']})
check('new target absent',MODULE not in {x['module'] for x in inputs['objects']})
check('complete runtime map unchanged',inputs['runtime_and_standard']==baseline['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
for row in inputs['runtime_and_standard']:
 assert pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(row['path']).stat().st_mode&0o777==row['permissions'],row['path']
check('all1476 current runtime bytes and permissions',True)
check('exact repaired source',pin(R/'source'/(MODULE+'.lean'))==metadata['source'])
check('exact unchanged complete literal audit',pin(R/'source'/(MODULE+'Audit.lean'))==metadata['audit']==baseline['sources']['consumer_audit']['binding'])
check('current source locators',source_publication['candidate']['commit']==inputs['source_commit'] and source_publication['candidate']['root']==inputs['source_root'] and source_publication['readback']['commit']==inputs['source_readback'] and source_publication['readback']['root']==inputs['source_readback_root'])
check('actual Root review schema',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['source_changes_requested']==[] and review['native_runs']==0 and review['current_public_arities']==[31,30,32,51] and review['additional_public_premises']==[])
check('current review candidate and readback',review['candidate']==source_publication['candidate'] and review['author_readback']==source_publication['readback'])
rp=next(x for x in review_rb['files'] if x['path']=='SOURCE_REVIEW.json')
check('current review whole pin',all(pin(R/'SOURCE_REVIEW.json')[k]==rp[k] for k in ['bytes','sha256','git_blob_sha1']) and review_rb['source']['commit']==REVIEW_COMMIT)
check('full source interface repair review',review['whole_five_group_inverse'] and review['original_headers']==11 and review['actual51_body_unchanged'] and review['audit_unchanged'])
check('source/audit imports and all queries exact',inputs['targets']==baseline['targets'] and inputs['explicit_imports']==baseline['explicit_imports'] and inputs['explicit_project_imports']==baseline['explicit_project_imports'])
source_text=(R/'source'/(MODULE+'.lean')).read_text();audit_text=(R/'source'/(MODULE+'Audit.lean')).read_text();target=inputs['targets'][0]
check('four source queries exact',[target['query_namespace']+x for x in re.findall(r'^#print axioms (.+)$',source_text,re.M)]==target['source_queries'] and len(target['source_queries'])==4)
check('four literal queries exact',re.findall(r'^#print axioms (.+)$',audit_text,re.M)==target['audit_queries'] and len(target['audit_queries'])==4)
check('single target only three stages',len(plan['stages'])==3 and {x['module'] for x in plan['stages']}=={MODULE})
check('same resource caps',template['limits']==json.loads((OLD/'PRELAUNCH_AUTHORITY.template.json').read_text())['limits'])
check('disabled authority',template['native_enabled'] is False and template['root_review_complete'] is False and template['approved_preparation_commit'] is None)
check('same Root task fence snapshot',snapshot['agentNumber']==468 and snapshot['fence']==1 and snapshot['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports')
check('full lower history832 exact',h['prior_full_history_lower_bound_seconds']=='832.00232754599588')
check('native564 exact',h['prior_comparable_native_seconds']=='564.53848449399588')
check('full failed wrapper charged',Decimal('763.23987527099588')+Decimal(failure['current_full_wrapper_seconds'])==Decimal(h['prior_full_history_lower_bound_seconds']))
check('full failed native interval charged',Decimal('509.04536259299588')+Decimal(failure['current_comparable_native_seconds'])==Decimal(h['prior_comparable_native_seconds']))
check('failed attempt remains rejected',failure['status']=='FAILED' and failure['generated_objects']=={} and len(failure['stages'])==1 and failure['stages'][0]['object'] is None and failure['stages'][0]['returncode']==1 and failure['stages'][0]['timed_out'] is False)
check('failed log and resources exact',pin(R/'reference/FAILED_ANCESTOR_COMPILE.log')==failure['stages'][0]['log_binding'] and pin(R/'reference/FAILED_ANCESTOR_RESOURCE.json')==failure['stages'][0]['resource_binding'])
check('earliest overhead unknown',h['historical_first_wrapper_overhead']=='UNKNOWN')
check('original153 separate unchanged',h['original153_separate_ledger']==json.loads((OLD/'PRIOR_ATTEMPT_HISTORY.json').read_text())['original153_separate_ledger'])
check('no cost reset',h['cost_reset'] is False)
check('diagnostic object excluded',h['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']})
for name,module in [('CHECKED_CARRIER_REUSE.json','ExistingNeutralBandRunSupplier'),('CHECKED_FIRST_EXIT_REUSE.json','LowerFirstExitCarryPorts'),('CHECKED_LONG_EXIT_REUSE.json','LowerLongExitCarryPorts')]:
 reuse=json.loads((R/name).read_text());row=next(x for x in inputs['objects'] if x['module']==module)
 check('exact accepted reuse '+module,pin(R/name)==pin(OLD/name) and reuse['object']==row['binding'] and reuse['repeat_stages_allowed']==0 and [x['stage'] for x in reuse['stages']]==['compile','official_replay','literal_audit'] and all(x['returncode']==0 and not x['timed_out'] and x['object']==row['binding'] for x in reuse['stages']))
for name in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','objects/'+MODULE+'.olean']:
 check('disabled absent '+name,not (R/name).exists())
put('CURRENT_PREPARATION_DATA.json',{'schema':1,'status':'PASS_DISABLED_ANCESTOR_FILTER_PROOF_REPAIR_RETRY_BINDINGS','checks':checks,'passed':len(checks),'failed':0,'old_suites_rerun':0,'runner_calls':0,'native_calls':0})
put('README.md','# Disabled AncestorFilter proof-repair retry\n\nThis preparation changes only the reviewed proof terms, their exact immutable source/review bindings 和 the preserved failed-attempt accounting. All65 accepted object identities,1471 standard objects, five runtime components, full literal audit, four source/four literal queries 和 the successful native stage/cleanup engine remain exact. Existing objects are hardlinked; no accepted parent stage repeats.\n\nThe planned stages are the repaired module compilation, same-object official replay 和 complete literal audit. Limits remain CPU0,60-second wall/CPU,8GiB memory,64MiB stack/log. Stop on the first failure. Full lower history832.00232754599588 和 comparable native564.53848449399588 retain the rejected70543 attempt 和 unknown earliest overhead. Original153 remains separate. Current controls, fresh Root authority 和 enabled readback are still required; this packet authorizes no launch.\n')
names=sorted(str(x.relative_to(R)) for x in R.rglob('*') if x.is_file() and not x.is_relative_to(PK) and not x.is_relative_to(R/'objects') and x.name!='PUBLICATION_BUNDLE.json')
for name in names:transfer(R/name,'packet/'+name)
files={n:(PK/n).read_text() for n in names};rows=[{'path':n,**pin(PK/n)} for n in names]
put('PUBLICATION_BUNDLE.json',{'files':files,'rows':rows})
print(json.dumps({'status':prep['status'],'files':len(rows),'checks':len(checks),'runner_operations':len(operations),'runner':pin(R/'verify_three_stages.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'native_calls':0}))
