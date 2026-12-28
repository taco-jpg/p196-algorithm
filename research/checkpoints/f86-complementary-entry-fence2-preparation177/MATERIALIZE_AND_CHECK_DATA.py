from pathlib import Path
import ast, hashlib, json, os, re, stat, time
root=Path(__file__).resolve().parent
def read(name): return json.loads((root/name).read_text())
def fingerprint(path):
 p=Path(path); n=p.stat().st_size; s=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as stream:
  for part in iter(lambda:stream.read(1048576),b''): s.update(part);g.update(part)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def core(x):return {k:x[k] for k in ('bytes','sha256','git_blob_sha1','mode')}
checks=[]
def check(name,value):
 checks.append({'id':name,'pass':bool(value)})
 if not value:raise AssertionError(name)
started=time.monotonic_ns()
inputs=read('INPUT_BINDINGS.json'); authority=read('PRELAUNCH_AUTHORITY.json'); history=read('PRIOR_ATTEMPT_HISTORY.json')
plan=read('MATERIALIZATION_PLAN.json'); delta=read('RUNNER_DELTA.json'); input_delta=read('INPUT_BINDING_DELTA.json')
runner=(root/'verify_three_stages.py').read_text(); baseline=(root/'reference/PARENT_EXECUTED_RUNNER.py').read_text()
tree=ast.parse(runner);before_tree=ast.parse(baseline)
check('runner_current_fingerprint',fingerprint(root/'verify_three_stages.py')==delta['current_binding'])
check('runner_baseline_fingerprint',fingerprint(root/'reference/PARENT_EXECUTED_RUNNER.py')==delta['baseline']['binding'])
forward=baseline
for op in delta['operations']:
 check('forward_unique:'+op['id'],forward.count(op['before'])==1)
 forward=forward.replace(op['before'],op['after'],1)
check('whole_forward',forward==runner)
inverse=runner
for op in reversed(delta['operations']):
 check('inverse_unique:'+op['id'],inverse.count(op['after'])==1)
 inverse=inverse.replace(op['after'],op['before'],1)
check('whole_inverse',inverse==baseline)
check('twelve_groups',len(delta['operations'])==12)
old_parser=next(x for x in before_tree.body if isinstance(x,ast.FunctionDef) and x.name=='axiom_reports')
new_parser=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=='axiom_reports')
check('whole_axiom_parser_AST_exact',ast.dump(old_parser)==ast.dump(new_parser))
check('authority_disabled',authority['native_enabled'] is False and authority['root_review_complete'] is False and authority['new_processes_allowed']==0)
check('task_exact',authority['agent']==468 and authority['fence']==1 and authority['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native' and authority['task']['agentNumber']==468 and authority['task']['owner']=='bowen' and authority['task']['fence']==1)
check('source_commit_exact',authority['source_commit']==inputs['source_commit']=='6562321e3cccc2aa7e5d009ab687cbc70d2bf08d')
check('source_readback_exact',authority['source_readback']==inputs['source_readback']=='279ca991cc354c060492d892119e1cb96c57aa73')
check('module_exact',inputs['module']=='NormalSixteenHighBoundaryComplementaryEntry')
check('sole_explicit_import',inputs['explicit_imports']==inputs['explicit_project_imports']==['NormalSixteenMatchedReturnHighBoundary'])
check('counts',len(inputs['objects'])==70 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2)
check('input_map_fingerprint',fingerprint(root/'INPUT_BINDINGS.json')==input_delta['current'])
check('current_cost_zero_only',history['prior_consumed_seconds']=='0' and history['cost_reset'] is False and history['prior_current_candidate_attempts']==0)
check('parent_cost_retained',history['parent_all_component_seconds_separate']=='155.096689046' and history['parent_original_wrapper_status']=='WRAPPER_FAILED' and history['parent_data_only_correction_accepted'] is True)
check('parent_missing_metrics_retained',history['parent_audit_wait_start_and_cpu']=='UNKNOWN_NOT_SAVED' and history['parent_native_stage_reruns']==0)
check('older_costs_retained',history['older_positive_next_seconds_separate']=='87.721599706' and history['older_positive_next_failure_included']=='24.043558645' and history['older_upper_matched_seconds_separate']=='101.344612126')
baseline_inputs_path=Path('/workspace/scratch/cap-normal-sixteen-matched-return-high-boundary-first-native-0001/INPUT_BINDINGS.json')
check('old_input_map_bound',fingerprint(baseline_inputs_path)==core(input_delta['baseline']))
old_inputs=json.loads(baseline_inputs_path.read_text())
check('runtime_map_exact',inputs['runtime_and_standard']==old_inputs['runtime_and_standard'])
for index,row in enumerate(inputs['objects'][:69]):
 old=old_inputs['objects'][index]
 check('inherited_record:'+row['module'],{k:v for k,v in row.items() if k!='path'}=={k:v for k,v in old.items() if k!='path'})
check('sole_added_parent',inputs['objects'][-1]['module']=='NormalSixteenMatchedReturnHighBoundary' and inputs['objects'][-1]['binding']['sha256']=='f6c7a42cb148ec897c0afd62abcaea894b4060b7249662d8d10d2ec857ccac86')
source=(root/('source/'+inputs['module']+'.lean')).read_text(); audit=(root/('source/'+inputs['module']+'Audit.lean')).read_text()
names=ast.literal_eval(next(x.value for x in tree.body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='names' for t in x.targets)))
source_namespace=re.findall(r'^namespace (\S+)$',source,re.M)
audit_namespace=re.findall(r'^namespace (\S+)$',audit,re.M)
check('single_source_namespace',source_namespace==['P196.Research.NormalSixteenHighBoundaryComplementaryEntry'])
check('single_audit_namespace',audit_namespace==['P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit'])
check('source_queries_exact',re.findall(r'^#print axioms (\S+)$',source,re.M)==names and len(names)==3)
check('audit_queries_exact',re.findall(r'^#print axioms (\S+)$',audit,re.M)==['literal_'+n for n in names])
check('source_query_prefix',("source_names=['"+source_namespace[0]+".'+x for x in names]") in runner)
check('audit_query_prefix',("audit_names=['"+audit_namespace[0]+".literal_'+x for x in names]") in runner)
check('strict_same_object_replay',"if kind=='official_replay':assert log.read_bytes()==b''" in runner and "assert object_binding==report['generated_objects'][name]" in runner)
check('strict_tuple_guards',"authority['agent']==468 and authority['fence']==1" in runner and "authority['task']['fence']==1" in runner)
check('no_prior_current_execution',not(root/'ACTIVATION_CONSUMED.json').exists() and not(root/'LEAN_VERIFICATION.json').exists() and not(root/'objects'/('NormalSixteenHighBoundaryComplementaryEntry.olean')).exists())
source_rows=[]
for key,row in inputs['sources'].items():
 p=Path(row['path']);os.chmod(p,row['permissions'])
 check('source_bytes:'+key,fingerprint(p)==row['binding'])
 check('source_mode:'+key,stat.S_IMODE(p.stat().st_mode)==row['permissions'])
 source_rows.append({'kind':key,**row,'actual':fingerprint(p)})
object_rows=[]
for plan_row,row in zip(plan['objects'],inputs['objects']):
 src=Path(plan_row['source']);dst=Path(row['path'])
 check('link_plan:'+row['module'],str(dst)==plan_row['destination'] and plan_row['binding']==row['binding'] and plan_row['permissions']==row['permissions'])
 actual=fingerprint(src)
 if actual!=row['binding'] or stat.S_IMODE(src.stat().st_mode)!=row['permissions']:raise AssertionError('parent object '+str(src))
 dst.parent.mkdir(parents=True,exist_ok=True)
 if not dst.exists():os.link(src,dst);kind='hardlink'
 else:kind='existing_exact_path'
 after=fingerprint(dst)
 if after!=row['binding'] or stat.S_IMODE(dst.stat().st_mode)!=row['permissions']:raise AssertionError('destination '+str(dst))
 object_rows.append({'module':row['module'],'source':str(src),'destination':str(dst),'binding':after,'permissions':row['permissions'],'materialization':kind,'same_device_inode':src.stat().st_dev==dst.stat().st_dev and src.stat().st_ino==dst.stat().st_ino})
runtime_checks=0
for row in inputs['runtime_and_standard']:
 if fingerprint(row['path'])!=core(row) or stat.S_IMODE(Path(row['path']).stat().st_mode)!=row['permissions']:raise AssertionError(row['path'])
 runtime_checks+=1
check('all_current_object_paths',len(object_rows)==70 and all(x['same_device_inode'] for x in object_rows))
check('all_runtime_entries',runtime_checks==1476)
check('proposed_CPU2_available',2 in os.sched_getaffinity(0))
check('no_native_launched',not(root/'ACTIVATION_CONSUMED.json').exists() and not(root/'LEAN_VERIFICATION.json').exists())
report={'schema':1,'status':'PASS_DISABLED_CURRENT_DATA_AND_PHYSICAL_MATERIALIZATION','check_count':len(checks),'failed':sum(not c['pass'] for c in checks),'checks':checks,'objects':object_rows,'runtime_and_standard_count':runtime_checks,'runtime_map_byte_exact_to_parent':True,'runtime_and_standard_all_bytes_modes_exact':True,'sources':source_rows,'source_namespace':source_namespace[0],'audit_namespace':audit_namespace[0],'query_names':names,'allowed_CPU_list':sorted(os.sched_getaffinity(0)),'proposed_CPU':2,'runner':fingerprint(root/'verify_three_stages.py'),'inputs':fingerprint(root/'INPUT_BINDINGS.json'),'authority':fingerprint(root/'PRELAUNCH_AUTHORITY.json'),'history':fingerprint(root/'PRIOR_ATTEMPT_HISTORY.json'),'data_elapsed_seconds':(time.monotonic_ns()-started)/1e9,'lean_processes':0,'controller_imports_or_executions':0,'native_enabled':False,'new_object':None}
(root/'PHYSICAL_MATERIALIZATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':report['check_count'],'objects':len(object_rows),'runtime':runtime_checks,'sources':len(source_rows),'data_elapsed_seconds':report['data_elapsed_seconds'],'native':0}))
