from pathlib import Path
import ast,hashlib,json,re,sys
root=Path(sys.argv[1]);out=Path(sys.argv[2])
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads((root/p).read_text())
checks=[]
def ck(name,ok):checks.append({'id':name,'pass':bool(ok)})
inp=read('INPUT_BINDINGS.json');authority=read('PRELAUNCH_AUTHORITY.json');publication=read('PRELAUNCH_PUBLICATION.json');history=read('PRIOR_ATTEMPT_HISTORY.json');physical=read('PHYSICAL_MATERIALIZATION.json');delta=read('CURRENT_RUNNER_DELTA.json');claim=read('CURRENT_CLAIMS_177.json')['root_column50_claim_latest']['task'];review=read('provenance/SOURCE_REVIEW.json')
script=(root/'verify_six_stages.py').read_text();tree=ast.parse(script)
literals={}
for node in tree.body:
 if isinstance(node,ast.Assign):
  for target in node.targets:
   if isinstance(target,ast.Name) and target.id in ['flags','limits','component_specs']:
    literals[target.id]=ast.literal_eval(node.value)
specs=literals['component_specs']
ck('exact_two_components',len(specs)==2 and [x[0] for x in specs]==inp['component_order']==['OneTenEightSeventeenFullPhaseBExit','SeventeenOneU26OneVariablePhaseBExit'])
ck('exact_four_roles',[x[1:3] for x in specs]==[['generic_source','generic_audit'],['source','audit']])
ck('six_stages_only',len(specs)*3==6 and authority['new_processes_allowed']==6)
ck('cpu3_unchanged_limits',literals['limits']==authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
ck('strict_lean_flags',literals['flags']==['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'])
ck('disabled_authority',authority['native_enabled'] is False and authority['root_review_complete'] is False)
ck('current_task_full_snapshot',authority['task']==claim and claim['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation' and claim['agentNumber']==authority['agent']==468 and claim['owner']=='bowen' and claim['fence']==authority['fence']==5)
ck('source_authority_pair',authority['source_commit']==inp['source_commit']=='ccb095d79b6a31a0b6a2d95c00db8a82333f0a29' and inp['source_readback']=='6ed84c58e27ec16fda897e3d6d3468e3ca22babe')
ck('genuine_current_peer',review['candidate']['commit']==inp['source_commit'] and review['current_independent_checks']['passed']==208 and review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['compiled'] is False)
ck('disabled_publication',publication['status']=='DISABLED_NO_ENABLED_PRELAUNCH_PUBLICATION' and publication['commit'] is None)
for key,file in [('runner','verify_six_stages.py'),('inputs','INPUT_BINDINGS.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),('authority','PRELAUNCH_AUTHORITY.json')]:ck('disabled_pin_'+key,publication[key]==pin(root/file))
known={x['module']:x for x in inp['objects']}
ck('exact121_input_map',len(known)==len(inp['objects'])==121)
ck('physical121_and_runtime1476',physical['object_count']==121 and physical['runtime_count']==1476 and physical['source_count']==4 and physical['input_map']==pin(root/'INPUT_BINDINGS.json') and all(x['pass'] for x in physical['runtime_results']))
ck('complete_physical_input_bindings',all(x['binding']==known[x['module']]['binding'] and x['path']==known[x['module']]['path'] and x['same_inode'] and x['pass'] for x in physical['objects']))
ck('whole_runtime_baseline_retained',physical['phase99_subset_verified'] and physical['parent118_retained'] and physical['added_checked_outputs']==3)
ck('exact_runtime_counts',len(inp['runtime_and_standard'])==1476)
ck('fresh_targets_absent',all(not (root/'objects'/(x[0]+'.olean')).exists() for x in specs))
ck('no_current_process_started',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and physical['native_processes']==0)
ck('ten_whole_inverses',len(delta['groups'])==10 and delta['whole_inverse_exact'] and physical['exact_forward_inverse_groups']==10)
baseline=(root/'history/BASELINE_VERIFY_SIX_STAGES.py').read_text();inverse=script
for op in reversed(delta['groups']):
 ck('inverse_'+op['label'],inverse[op['offset']:op['offset']+len(op['after'])]==op['after'])
 inverse=inverse[:op['offset']]+op['before']+inverse[op['offset']+len(op['after']):]
ck('whole_baseline_recovered',inverse==baseline)
commands=[]
for index,(name,source_key,audit_key,endpoints,audit_queries) in enumerate(specs):
 source=Path(inp['sources'][source_key]['path']).read_text();audit=Path(inp['sources'][audit_key]['path']).read_text()
 ck(name+'_source_bytes',pin(inp['sources'][source_key]['path'])==inp['sources'][source_key]['binding'])
 ck(name+'_audit_bytes',pin(inp['sources'][audit_key]['path'])==inp['sources'][audit_key]['binding'])
 ck(name+'_source_namespace',re.findall(r'^namespace (.+)$',source,re.M)==['P196.Research.'+name])
 ck(name+'_exact_source_print',re.findall(r'^#print axioms (.+)$',source,re.M)==endpoints)
 ck(name+'_global_audit_print',not re.findall(r'^namespace (.+)$',audit,re.M) and re.findall(r'^#print axioms (.+)$',audit,re.M)==audit_queries)
 for role,text in [(source_key,source),(audit_key,audit)]:
  imports=re.findall(r'^import (.+)$',text,re.M);file=inp['sources'][role]['relative_path']
  ck(role+'_exact_imports',imports==inp['component_imports'][file])
  ck(role+'_imports_in_accepted_or_current_target',all(x in known or (role==audit_key and x==name) for x in imports))
 commands.extend([{'label':f'{index*3+1:02d}_compile','module':name,'stage':'compile','source_role':source_key,'query_names':['P196.Research.'+name+'.'+x for x in endpoints]},{'label':f'{index*3+2:02d}_official_replay','module':name,'stage':'official_replay','same_object':str(root/'objects'/(name+'.olean'))},{'label':f'{index*3+3:02d}_literal_audit','module':name,'stage':'literal_audit','source_role':audit_key,'query_names':audit_queries}])
ck('parent_cost_retained',history['prior_consumed_seconds']=='1102.1589683719926' and history['cost_reset'] is False)
ck('separate_phase_cost_retained',history['separate_phase_b_history']['full_component_seconds']=='191.541972642' and history['separate_phase_b_history']['original_failure_seconds']=='184.989905597')
fix=read('history/EXACT_INTEGER_RESTORATION.json')
ck('integer_history_preserved',fix['status']=='PASS_EXACT_INHERITED_NANOSECOND_RESTORATION' and len(fix['differences'])==71 and fix['after']==pin(root/'INPUT_BINDINGS.json') and fix['native_processes']==0)
ck('no_parent_rerun_or_pool_change',inp['accepted_supplier_reruns']==0 and inp['global_pool_change'] is False and inp['new_native_processes']==0)
report={'schema':1,'status':'PASS_CURRENT_DISABLED_CONTROL_BINDINGS' if all(x['pass'] for x in checks) else 'FAIL_CURRENT_DISABLED_CONTROL_BINDINGS','checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'actual_stage_plan':commands,'native_processes':0,'controller_executed':False,'historical_suite_reruns':0,'source_author144_rerun':False}
out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'failures':[x for x in checks if not x['pass']]}))
