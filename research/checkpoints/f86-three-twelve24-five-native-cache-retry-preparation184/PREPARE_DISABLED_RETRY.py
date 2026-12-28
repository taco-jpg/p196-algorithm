from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,stat,sys,time,traceback
spec=json.loads(Path(sys.argv[1]).read_text());root=Path(spec['directory'])
assert str(root)=='/workspace/scratch/uniform-three-twelve24-five-native-cache-retry184'
assert not root.exists(), 'Fresh disabled directory required'
root.mkdir()
def fp(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def dump(name,value):
 p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n');return fp(p)
for name,body in spec['files'].items():
 p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body)
baseline=json.loads((root/'baseline/INPUT_BINDINGS.json').read_text())
old_history=json.loads((root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text())
closed=json.loads((root/'reference/Closed68369/LEAN_VERIFICATION.json').read_text())
closed_binding=json.loads((root/'CLOSED_COLUMN_BINDING.json').read_text())
cache=json.loads((root/'CACHE_MANIFEST.json').read_text())
profile=json.loads((root/'ENVIRONMENT_PROFILE.json').read_text())
source_root=root/'source';objects=root/'objects';objects.mkdir()
inputs=copy.deepcopy(baseline)
inputs['status']='DISABLED_CACHE_WALL120_CANONICAL_RETRY'
inputs['runtime_root']=cache['cache_root'];inputs['standard_runtime_root']=cache['original_runtime_root']
mapping={x['source_path']:x['cache_path'] for x in cache['files']}
for row in inputs['runtime_and_standard']:
 if row['kind']=='runtime':row['path']=mapping[row['path']]
inputs['runtime_map_reused_from']={'commit':'e3fcf07c78cbd5420a94741f5355e9634c4b6192','readback':'5055e4e7a022087dd0e8f824b43e720005ba79e5','root':'research/checkpoints/f86-three-twelve-carry-balance24-first-native-preparation182','file':'INPUT_BINDINGS.json','binding':fp(root/'baseline/INPUT_BINDINGS.json'),'hosting_delta':'Exactly five native paths; all standard paths, hashes, modes and permissions are retained.'}
for key,row in inputs['sources'].items():
 p=source_root/row['relative_path'];os.chmod(p,row['permissions']);row['path']=str(p)
assert len(inputs['objects'])==1
prior_object=baseline['objects'][0];record=inputs['objects'][0]
target=objects/(record['module'].replace('.','/')+'.olean');target.parent.mkdir(parents=True,exist_ok=True)
os.link(prior_object['path'],target);record['path']=str(target)
inputs['search_path']=dict(profile['environment'])
inputs['search_path']['LEAN_PATH']=inputs['search_path']['LEAN_PATH'].replace('<OWNER_EXACT_PROJECT_OBJECT_ROOT>',str(objects))
inputs['input_object_custody']='Exact sole accepted Foundation hardlinked from prior preparation; no provider request or accepted native stage repeated.'
inputs['runtime_cache_binding']={'commit':'ee2612722d1bd6db9ce1f3f369cf4fc388dc10c2','readback':'5a5aa8a81f26e9604884e5ddd0b345050f7cdb8e','manifest_binding':fp(root/'CACHE_MANIFEST.json')}
input_binding=dump('INPUT_BINDINGS.json',inputs)
dump('INPUT_CUSTODY.json',{'schema':1,'status':'EXACT_ACCEPTED_FOUNDATION_ONLY','baseline_input_binding':fp(root/'baseline/INPUT_BINDINGS.json'),'original_record':prior_object,'current_record':record,'physical_hardlink':os.path.samefile(prior_object['path'],target),'source_import_unchanged':True,'new_provider_requests':0,'accepted_native_repeats':0})
history={'schema':1,'status':'DISABLED_RETRY_WITH_COMPLETE_CLOSED_FIRST_ATTEMPT','prior_consumed_seconds':'1628.4228385869926','cost_reset':False,'previous_column_history_binding':fp(root/'baseline/PRIOR_ATTEMPT_HISTORY.json'),'previous_column_history':old_history,'latest_closed_column_attempt':closed_binding,'separate_phase_b_history':old_history['separate_phase_b_history'],'separate_phase_b_seconds':'191.541972642','ledgers_not_silently_combined':True,'new_component_prior_seconds':'119.071192418','new_native_processes':0,'accepted_parent_replays':0,'accounting_scope':old_history['accounting_scope'],'lower_history_included':False,'original153_history_included':False,'column_serialization':{'status':'CURRENT_CLOSED_COLUMN_BOUND_ROOT_SERIALIZES_NEXT_LAUNCH','closed_report_binding':closed_binding['report_binding'],'closed_session':68369,'native_started_after_that_report':0},'runtime_cache_copy_accounting_separate':{'manifest_binding':fp(root/'CACHE_MANIFEST.json'),'materialization_seconds':cache['materialization_seconds'],'native_column_cost_increase':'0'},'current_scope':'One unchanged ThreeTwelve24 module, compile/default official replay/full literal audit. Five exact native cache files and wall120/CPU60 only; no source repair or cause inference.'}
history_binding=dump('PRIOR_ATTEMPT_HISTORY.json',history)
authority=json.loads((root/'baseline/PRELAUNCH_AUTHORITY.json').read_text())
authority.update(status='DISABLED_THREETWELVE24_CACHE_WALL120_RETRY',native_enabled=False,root_control_review_source=None,new_processes_allowed=0,intended_maximum_stages=3,root_review_complete=False,column_ledger_serialization_review_complete=False,runtime_hosting_review_complete=False,wall120_cpu60_review_complete=False,column_ledger_binding=history_binding,runtime_cache_manifest_binding=fp(root/'CACHE_MANIFEST.json'),prior_consumed_seconds=history['prior_consumed_seconds'],task_snapshot_qualification='Recovered fence6 identity is preserved historically; only a fresh unexpired Root grant can activate this preparation.')
authority['limits']['wall_seconds']=120
dump('PRELAUNCH_AUTHORITY.json',authority)
dump('ACTIVATION_CONTRACT.json',{'schema':1,'status':'ROOT_ONLY_DISABLED','required_publication_bindings':spec['activation_fields'],'approved_preparation_commit':None,'enabled_authority_must_reference_prior_preparation':True,'post_publication_descriptor_names_enabled_commit':True,'fresh_current_task':{'agent':468,'fence':6,'taskId':'p196-f86-u26-one-sevenrows49-column50-continuation'},'limits':authority['limits'],'maximum_processes':3,'stage_order':['compile','official_replay','literal_audit'],'stop_on_first_failure':True,'native_enabled':False})
def diffs(a,b,path=None):
 path=[] if path is None else path
 if type(a)==type(b) and a==b:return []
 if isinstance(a,dict) and isinstance(b,dict):
  out=[]
  for k in a:
   if k not in b:out.append({'op':'remove','path':path+[k],'before':a[k]})
  for k in b:
   if k not in a:out.append({'op':'add','path':path+[k],'after':b[k]})
   else:out.extend(diffs(a[k],b[k],path+[k]))
  return out
 if isinstance(a,list) and isinstance(b,list) and len(a)==len(b):
  return [o for i,(x,y) in enumerate(zip(a,b)) for o in diffs(x,y,path+[i])]
 return [{'op':'replace','path':path,'before':a,'after':b}]
def apply_ops(value,ops,inverse=False):
 value=copy.deepcopy(value)
 for op in (list(reversed(ops)) if inverse else ops):
  action=op['op'];path=op['path'];parent=value
  for key in path[:-1]:parent=parent[key]
  key=path[-1]
  if inverse:
   if action=='add':assert parent[key]==op['after'];del parent[key]
   elif action=='remove':parent[key]=copy.deepcopy(op['before'])
   else:assert parent[key]==op['after'];parent[key]=copy.deepcopy(op['before'])
  elif action=='remove':assert parent[key]==op['before'];del parent[key]
  elif action=='add':assert key not in parent;parent[key]=copy.deepcopy(op['after'])
  else:assert parent[key]==op['before'];parent[key]=copy.deepcopy(op['after'])
 return value
ops=diffs(baseline,inputs)
assert apply_ops(baseline,ops)==inputs and apply_ops(inputs,ops,True)==baseline
dump('INPUT_EXACT_DELTA.json',{'schema':1,'baseline':fp(root/'baseline/INPUT_BINDINGS.json'),'current':input_binding,'operations':ops,'exact_forward_and_inverse':True,'raw_baseline_body_preserved':True,'raw_integer_values_preserved':True})
hops=[]
for key in sorted(set(old_history)|set(history)):
 if key not in old_history:hops.append({'op':'add','path':[key],'after':history[key]})
 elif key not in history:hops.append({'op':'remove','path':[key],'before':old_history[key]})
 elif old_history[key]!=history[key]:hops.append({'op':'replace','path':[key],'before':old_history[key],'after':history[key]})
assert apply_ops(old_history,hops)==history and apply_ops(history,hops,True)==old_history
dump('HISTORY_EXACT_DELTA.json',{'schema':1,'baseline':fp(root/'baseline/PRIOR_ATTEMPT_HISTORY.json'),'current':history_binding,'operations':hops,'exact_forward_and_inverse':True,'original_raw_report_unchanged':True})
checks=[]
def check(name,result):
 checks.append({'name':name,'pass':bool(result)})
 if not result:raise AssertionError(name)
started=time.monotonic_ns()
report={'schema':1,'status':'RUNNING_DATA_ONLY','checks':checks,'physical':[],'native_processes_started':0,'author_source_suites':0,'historical_suites':0}
def save_report():dump('CURRENT_DATA_REPORT.json',report)
try:
 runner=(root/'verify_three_stages.py').read_text();old_runner=(root/'baseline/verify_three_stages.py').read_text()
 ast.parse(runner);check('Current runner parses without controller execution',True)
 delta=json.loads((root/'RUNNER_EXACT_DELTA.json').read_text());forward=old_runner
 for op in delta['groups']:
  check('Unique forward runner region '+op['label'],forward.count(op['before'])==1)
  forward=forward.replace(op['before'],op['after'])
 check('Whole forward runner equality',forward==runner)
 inverse=runner
 for op in reversed(delta['groups']):
  check('Unique inverse runner region '+op['label'],inverse.count(op['after'])==1)
  inverse=inverse.replace(op['after'],op['before'])
 check('Whole inverse runner equality',inverse==old_runner)
 a=runner[runner.index('current_charge=Decimal(0)'):];b=old_runner[old_runner.index('current_charge=Decimal(0)'):]
 check('Only wait literal changes inside complete stage engine',a.replace('wall=Decimal(120)','wall=Decimal(60)')==b)
 check('Exact input JSON forward and inverse',apply_ops(baseline,ops)==inputs and apply_ops(inputs,ops,True)==baseline)
 check('Exact history forward and inverse',apply_ops(old_history,hops)==history and apply_ops(history,hops,True)==old_history)
 check('Raw closed report preserved',fp(root/'reference/Closed68369/LEAN_VERIFICATION.json')==closed_binding['report_binding'])
 check('Complete historical history preserved',closed['history']==old_history==history['previous_column_history'])
 check('Closed first input exact',closed['input_bindings']==fp(root/'baseline/INPUT_BINDINGS.json'))
 check('Closed compile failure retained',closed['status']=='FAILED' and closed['native_processes_started']==1 and len(closed['stages'])==1 and closed['generated_objects']=={} and closed['components']=={})
 st=closed['stages'][0]
 check('Closed empty-log timeout retains no object',st['returncode']==-9 and st['timed_out'] is True and st['object'] is None and st['query_reports']==[] and (root/'reference/Closed68369/01_compile.log').read_bytes()==b'')
 check('Closed exact prior and charge',closed['prior_consumed_seconds']=='1509.3516461689926' and closed['current_charge_seconds']=='119.071192418')
 check('Closed exact column arithmetic',Decimal(closed['prior_consumed_seconds'])+Decimal(closed['current_charge_seconds'])==Decimal(history['prior_consumed_seconds'])==Decimal('1628.4228385869926'))
 check('Original and retry stage scopes remain distinct',history['new_component_prior_seconds']=='119.071192418' and history['new_native_processes']==0 and history['accepted_parent_replays']==0)
 check('Separate histories not combined',history['separate_phase_b_seconds']=='191.541972642' and not history['lower_history_included'] and not history['original153_history_included'] and not history['cost_reset'])
 check('Only sole Foundation remains accepted input',len(inputs['objects'])==1 and record['module']=='P196.Foundations.LychrelDigitSums')
 check('Exact Foundation inode custody',os.path.samefile(prior_object['path'],target))
 check('All old object fields except owned path retained',{**record,'path':prior_object['path']}==prior_object)
 check('Exactly five runtime path changes',sum(x['path']!=y['path'] for x,y in zip(baseline['runtime_and_standard'],inputs['runtime_and_standard']))==5)
 check('All1471 standard records unchanged',[x for x in inputs['runtime_and_standard'] if x['kind']!='runtime']==[x for x in baseline['runtime_and_standard'] if x['kind']!='runtime'])
 check('All runtime nonpath fields unchanged',all({**x,'path':y['path']}==y for x,y in zip(inputs['runtime_and_standard'],baseline['runtime_and_standard'])))
 check('Explicit original stdlib and sysroot',inputs['search_path']['LEAN_PATH']==str(objects)+':'+cache['original_runtime_root']+'/lean4/lib/lean' and inputs['search_path']['LEAN_SYSROOT']==cache['original_runtime_root']+'/lean4')
 check('Exact cache compiler/checker/libraries',profile['compiler']==cache['cache_root']+'/lean4/bin/lean' and profile['checker']==cache['cache_root']+'/checker/.lake/build/bin/lean4checker' and inputs['search_path']['LD_LIBRARY_PATH']==cache['cache_root']+'/lean4/lib/lean')
 check('Cache complete exact five-file whitelist',cache['status']=='PASS_FIVE_NATIVE_FILES_EXACT_CACHE' and cache['cache_contains_only_declared_five_regular_files'] and cache['symlinks']==0 and len(cache['files'])==5)
 root_review=json.loads((root/'ROOT_CACHE_REVIEW.json').read_text())
 check('Genuine Root current cache review retained',root_review['status']=='PASS_INDEPENDENT_CURRENT_FIVE_FILE_HOSTING_REVIEW' and len(root_review['checks'])==60 and all(x['pass'] for x in root_review['checks']) and root_review['native_processes']==root_review['native_probes']==0 and root_review['native_grant'] is False)
 source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
 check('Existing exact source peer applies',source_review['candidate']['commit']==inputs['source_commit'] and source_review['readback']['commit']==inputs['source_readback'] and source_review['public_interface']['current_arity']==24 and source_review['native_acceptance'] is False)
 for key in ['source','audit']:
  check('Unchanged complete '+key,inputs['sources'][key]['binding']==baseline['sources'][key]['binding']==closed['sources'][key]['binding'])
  check('Exact owned '+key+' path',inputs['sources'][key]['path']==str(source_root/inputs['sources'][key]['relative_path']))
 recovery=json.loads((root/'CLAIM_RECOVERY.json').read_text());snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
 check('Exact recovered fence6 historical identity',snapshot==recovery['after']['root_column50_claim_latest'] and snapshot['task']['agentNumber']==468 and snapshot['task']['fence']==6)
 check('Disabled Root authority',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_control_review_source'] is None and not authority['root_review_complete'])
 check('Fresh hosting and limit reviews required',not authority['runtime_hosting_review_complete'] and not authority['wall120_cpu60_review_complete'] and not authority['column_ledger_serialization_review_complete'])
 check('Exact wall120 CPU60 remaining caps',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
 check('No existing output or consumed activation',not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists() and not (objects/'ThreeTwelveCarryBalanceReturn.olean').exists())
 check('No source/provider/accepted-stage execution',inputs['new_native_processes']==inputs['accepted_supplier_reruns']==0 and not inputs['global_pool_change'])
 physical=[]
 for kind,rows in [('object',inputs['objects']),('runtime_or_standard',inputs['runtime_and_standard']),('source',list(inputs['sources'].values()))]:
  for row in rows:
   p=Path(row['path']);expected=row['binding'] if 'binding' in row else {k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
   observed=fp(p);permissions=stat.S_IMODE(p.stat().st_mode)
   ok=observed==expected and permissions==row['permissions']
   check('Current physical '+str(p),ok)
   physical.append({'kind':kind,'path':str(p),'binding':observed,'permissions':permissions,'exact':ok})
 report['physical']=physical
 check('One plus1476 plus2 complete physical files',len(physical)==1479)
 report.update(status='PASS_CURRENT_DISABLED_CACHE_RETRY_DATA',passed=sum(x['pass'] for x in checks),failed=sum(not x['pass'] for x in checks),input_pointer_operations=len(ops),history_inverse_groups=len(hops),runner_inverse_groups=len(delta['groups']),physical_files=len(physical),physical_verification_seconds=str(Decimal(time.monotonic_ns()-started)/Decimal(10**9)),raw_native_report_integer_fields_preserved=True,performance_or_timeout_cause_inferred=False)
 save_report()
except BaseException as e:
 report.update(status='FAILED_DATA_ONLY_PRESERVED',passed=sum(x['pass'] for x in checks),failed=sum(not x['pass'] for x in checks),error={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()});save_report();raise
script_body=Path(__file__).read_text()
(root/'PREPARE_DISABLED_RETRY.py').write_text(script_body)
(root/'BUILD_SPEC.json').write_text(Path(sys.argv[1]).read_text())
dump('DATA_RECIPE.json',{'schema':1,'kind':'DATA_ONLY_FRESH_PREPARATION_AND_EXACT_BINDING_CHECK','builder':'PREPARE_DISABLED_RETRY.py','input':'BUILD_SPEC.json','seed_files':list(spec['files']),'author_source_suite_reexecutions':0,'native_executions':0,'historical_suite_reexecutions':0,'qualification':'This checked construction has a fresh-directory guard. Reusing accepted native objects does not reexecute any accepted compiler/checker/audit stage.'})
scope={'schema':1,'status':'COMPLETE_DISABLED_CACHE_WALL120_RETRY','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],'source_root':inputs['source_root'],'module':inputs['module'],'source_binding':inputs['sources']['source']['binding'],'audit_binding':inputs['sources']['audit']['binding'],'source_peer':authority['root_source_review'],'source_peer_readback':authority['root_source_review_readback'],'object_count':1,'runtime_entries':1476,'native_cache_files':5,'standard_original_paths':1471,'stage_count':3,'prior_column_seconds':history['prior_consumed_seconds'],'component_prior_seconds':history['new_component_prior_seconds'],'separate_phase_b_seconds':history['separate_phase_b_seconds'],'ledger_reset':False,'original153_changed':False,'lower_history_changed':False,'limits':authority['limits'],'fence':6,'runner_binding':fp(root/'verify_three_stages.py'),'input_binding':input_binding,'history_binding':history_binding,'runner_inverse_groups':len(delta['groups']),'input_pointer_operations':len(ops),'history_inverse_groups':len(hops),'current_data_passed':report['passed'],'current_data_failed':report['failed'],'physical_files':1479,'native_enabled':False,'native_processes':0,'accepted_stages_repeated':0,'source_or_audit_edits':0,'P196':'UNDECIDED','qualification':'The previous wall timeout is closed and preserved with unestablished cause. Exact five-file hosting plus wall120/CPU60 are current control changes, not mathematical acceptance.'}
dump('PREPARATION_SCOPE.json',scope)
files={}
for p in root.rglob('*'):
 if p.is_file() and 'objects' not in p.relative_to(root).parts and p.name!='PUBLICATION_BUNDLE.json':
  files[p.relative_to(root).as_posix()]=p.read_text()
bundle={'files':files,'rows':[{'path':k,**fp(root/k)} for k in sorted(files)]}
dump('PUBLICATION_BUNDLE.json',bundle)
print(json.dumps({'status':scope['status'],'files':len(files),'data_passed':report['passed'],'data_failed':report['failed'],'physical_files':1479,'runner_groups':len(delta['groups']),'input_operations':len(ops),'history_groups':len(hops),'runner':scope['runner_binding'],'inputs':input_binding,'history':history_binding,'native_processes':0}),flush=True)
