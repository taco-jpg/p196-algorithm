from pathlib import Path
import ast, hashlib, json, re, sys

root=Path(sys.argv[1]); records=[]
def check(name,value):
    records.append({'name':name,'pass':bool(value)})
def read(name):return (root/name).read_text()
def load(name):return json.loads(read(name))
def pin(name):
    b=(root/name).read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),
      git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')

runner=read('verify_three_stages.py'); old=read('baseline/verify_three_stages.py')
delta=load('RUNNER_DELTA.json'); parsed=ast.parse(runner)
check('Python AST parses without importing or executing runner',isinstance(parsed,ast.Module))
check('Current runner exact fingerprint',delta['current_binding']==pin('verify_three_stages.py'))
check('Baseline runner exact fingerprint',delta['baseline_binding']==pin('baseline/verify_three_stages.py'))
forward=old
for i,op in enumerate(delta['operations']):
    check('Unique forward operation '+str(i+1),forward.count(op['before'])==1)
    forward=forward.replace(op['before'],op['after'],1)
check('Five forward groups reproduce entire current runner',len(delta['operations'])==5 and forward==runner)
inverse=runner
for i,op in enumerate(reversed(delta['operations'])):
    check('Unique inverse operation '+str(i+1),inverse.count(op['after'])==1)
    inverse=inverse.replace(op['after'],op['before'],1)
check('Complete inverse recovers all32109 baseline bytes',inverse==old and len(old.encode())==32109)
anchor='current_charge=Decimal(0)\nactive=None\nprocess=None\ntry:\n'
check('Whole native stage engine and durable cleanup unchanged',runner[runner.index(anchor):]==old[old.index(anchor):])
check('Same resource envelope declaration',"limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}" in runner)
check('First authority guard blocks disabled intake',runner.index("assert authority['native_enabled'] is True")<runner.index('precheck=check_static()'))
check('Same516/f7 exact task checked at both authority fields',"authority['agent']==516 and authority['fence']==7" in runner and "authority['task']['agentNumber']==516 and authority['task']['fence']==7" in runner)
check('Exact Root column task guard',"authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'" in runner)
check('Task expiry retained before every stage',"assert authority['task']['expiresAt']>time.time_ns()//1000000, 'Task lease expired before next launch'" in runner)
check('Full-log axiom parser unchanged',runner[runner.index('def axiom_reports('):runner.index("assert authority['native_enabled']")]==old[old.index('def axiom_reports('):old.index("assert authority['native_enabled']")])

inputs=load('INPUT_BINDINGS.json'); previous=load('baseline/INPUT_BINDINGS.json'); inpdelta=load('INPUT_DELTA.json')
check('Input exact fingerprint',inpdelta['current_binding']==pin('INPUT_BINDINGS.json'))
check('Input baseline exact fingerprint',inpdelta['baseline_binding']==pin('baseline/INPUT_BINDINGS.json'))
restored=json.loads(json.dumps(inputs))
for op in reversed(inpdelta['operations']):restored[op['key']]=op['before']
check('Fourteen input-key inverse exact',len(inpdelta['operations'])==14 and restored==previous)
check('All1476 runtime rows unchanged',inputs['runtime_and_standard']==previous['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('Exactly1471 standard and5 native runtime entries',sum(x['kind']=='standard' for x in inputs['runtime_and_standard'])==1471 and sum(x['kind']=='runtime' for x in inputs['runtime_and_standard'])==5)
check('Runtime cache manifest exact',inputs['runtime_cache_binding']['manifest_binding']==pin('CACHE_MANIFEST.json'))
check('Original stdlib search remains explicit',inputs['search_path']['LEAN_PATH']==str(root/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean')
check('RAM executable profile retained',{k:v for k,v in inputs['search_path'].items() if k!='LEAN_PATH'}=={k:v for k,v in previous['search_path'].items() if k!='LEAN_PATH'})
check('Target source identity exact',inputs['source_commit']=='051eb29373430413d3183714cafcac537fed90af' and inputs['source_readback']=='d21b47b191f82568102a0062db557a705f180863')
check('Sole explicit accepted project import',inputs['explicit_imports']==inputs['explicit_project_imports']==['ActualAncestorPhaseClosure'])

graph=load('reference/Closure/FINAL_DEPENDENCY_INTAKE.json'); subset=load('SUBSET_DEPENDENCY_INTAKE.json')
nodes={x['module']:x for x in graph['nodes']}; selected={x['module']:x for x in subset['nodes']}; seen=set()
def walk(n):
    if n in seen:return
    seen.add(n)
    for v in nodes[n]['source_imports']:walk(v)
walk('ActualAncestorPhaseClosure')
check('Exact33-node transitive set from reviewed41 graph',len(seen)==33 and set(selected)==seen and len(nodes)==41)
check('Exactly8 unrelated graph nodes excluded',set(subset['excluded_modules'])==set(nodes)-seen and len(subset['excluded_modules'])==8)
check('Subset graph whole binding',subset['whole_graph_binding']==pin('reference/Closure/FINAL_DEPENDENCY_INTAKE.json'))
check('Genuine graph closure main binding',subset['source_closure_authority']['review_binding']==pin('reference/Closure/ROOT_CLOSURE_REVIEW.json'))
check('Genuine graph closure readback binding',subset['source_closure_authority']['sidecar_binding']==pin('reference/Closure/SOURCE_READBACK.json'))
check('Foundation leaf qualification retained',selected['P196.Foundations.LychrelDigitSums']==nodes['P196.Foundations.LychrelDigitSums'])
check('All32 source-backed node bindings retained',all(all(n[k]==nodes[n['module']][k] for k in ['source_path','source_binding','source_imports','accepted_object']) for n in subset['nodes'] if n['module']!='P196.Foundations.LychrelDigitSums'))
check('Exact33 input object identities from graph',len(inputs['objects'])==33 and {r['module']:r['binding'] for r in inputs['objects']}=={k:nodes[k]['accepted_object'] for k in seen})
check('Exact accepted subset byte total',sum(r['binding']['bytes'] for r in inputs['objects'])==73411688)
check('All target module paths in single owned overlay',all(Path(r['path'])==root/'objects'/(r['module'].replace('.','/')+'.olean') for r in inputs['objects']))
material=load('PHYSICAL_MATERIALIZATION.json')
check('Saved physical materialization completed once',material['status']=='PASS_DATA_ONLY_EXACT_MATERIALIZATION' and material['object_count']==33 and material['runtime_and_standard_count']==1476)
check('All33 objects are same-device exact hardlinks',all(x['method']=='same_device_hardlink' and x['same_inode'] for x in material['objects']))
check('Saved physical rows match current input bindings',{x['module']:x['binding'] for x in material['objects']}=={x['module']:x['binding'] for x in inputs['objects']})
check('Saved physical runtime list exact',material['complete_runtime_paths']==[x['path'] for x in inputs['runtime_and_standard']])
check('No physical scan or native replay asserted anew',material['native_runs']==material['accepted_stage_replays']==0)

peer=load('SOURCE_REVIEW.json'); binding=load('SOURCE_REVIEW_BINDING.json')
check('Genuine source peer and complete readback exact',binding['review_commit']=='99c707fde1eec22c3a5890b5940ef38f74f232d4' and binding['review_readback']=='ff988ecbb1c81e3b653183b418cc2c8271b929df')
check('Genuine peer bodies bound',binding['review_binding']==pin('SOURCE_REVIEW.json') and binding['readback_binding']==pin('reference/Peer/SOURCE_READBACK.json'))
check('Source-only peer status retained',peer['status']=='PASS_GENUINE_INDEPENDENT_SOURCE_ONLY_UNCOMPILED' and peer['compiled'] is False and peer['native_acceptance'] is False)
check('Reviewed13/21 interfaces retained',peer['coverage']['public_arities']==[13,21])
texts={}
for key,row in inputs['sources'].items():
    name='source/'+row['relative_path'];texts[key]=read(name)
    check('Frozen '+key+' body exact',pin(name)==row['binding']=={k:peer[key][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    check('Owned '+key+' path and readonly permissions',Path(row['path'])==root/name and (root/name).stat().st_mode&0o777==row['permissions']==0o444)
check('Complete reviewed source/literal headers present',all(x['complete_source_header'] in texts['source'] and x['complete_literal_header'] in texts['audit'] for x in peer['interfaces']))
check('Source syntax queries are namespace-local',re.findall(r'^#print axioms\s+(\S+)\s*$',texts['source'],re.M)==[x['source_name'] for x in peer['interfaces']])
check('Audit syntax queries are global exact names',re.findall(r'^#print axioms\s+(\S+)\s*$',texts['audit'],re.M)==[x['literal_name'] for x in peer['interfaces']] and not re.search(r'^namespace\s+',texts['audit'],re.M))
check('Resolved source and global audit parser lists exact',"component_specs=[['MatchedZeroReflectedSuccessor','source','audit',['same_matched_zero_reflected_zero_successor','same_matched_zero_low00_high100_upper_successor'],['literal_same_matched_zero_reflected_zero_successor','literal_same_matched_zero_low00_high100_upper_successor']]]" in runner)

history=load('PRIOR_ATTEMPT_HISTORY.json'); ledger=load('LATE_COLUMN_LEDGER.json'); authority=load('PRELAUNCH_AUTHORITY.json'); publication=load('PRELAUNCH_PUBLICATION.json')
check('Complete old history retained as exact body',history['previous_history_binding']==pin('baseline/PRIOR_ATTEMPT_HISTORY.json'))
check('Successful supplier24 report retained exactly',history['known_closed_supplier']['report_binding']==pin('reference/Supplier24/LEAN_VERIFICATION.json'))
check('Known column lower bound1708 retained',history['known_prior_consumed_seconds']==ledger['base_seconds']=='1708.0352876629926')
check('New target prior cost remains0',history['new_component_prior_seconds']==ledger['component_prior_seconds']==authority['component_prior_seconds']=='0')
check('Separate191.541972642 ledger never combined',history['separate_phase_b_seconds']==ledger['separate_phase_b_seconds']==authority['separate_phase_b_seconds']=='191.541972642')
check('Actual operative ledger remains unresolved',ledger['prior_consumed_seconds'] is None and ledger['status']=='PENDING_ROOT_SERIALIZED_CLOSED_COLUMN_LEDGER')
check('Root GenericInterior intervening charge cannot be omitted by current launch',ledger['no_other_native_running'] is False and ledger['root_serialization_review_complete'] is False and "ledger['status']=='ROOT_CLOSED_COLUMN_LEDGER_BOUND'" in runner)
check('Exact closed-event binding loop in proposed runner',"assert pin(root/event['report_file'])==event['report_binding']" in runner and "Decimal(event['prior_seconds'])==running_total" in runner and "Decimal(event['new_column_seconds'])==running_total" in runner)
check('Disabled authority has no native permission',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
check('Disabled publication has no commit or grant',publication['status']=='DISABLED_PREPARATION_NOT_AN_ENABLED_PRELAUNCH' and publication['commit'] is None and publication['readback'] is None)
check('Root current review pending explicitly',load('ROOT_CURRENT_CONTROL_REVIEW.json')['status']=='PENDING_ROOT_CURRENT_CONTROL_REVIEW')
check('Historical snapshot cannot be mistaken for grant','fresh Root snapshot and grant are required' in authority['task_snapshot_qualification'])
check('No activation record or native report exists',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('No target object exists',not (root/'objects/MatchedZeroReflectedSuccessor.olean').exists())
check('All three preparation findings retained',all((root/p).is_file() for p in ['preparation_history/BUILD_ATTEMPT_01_FAILURE.json','preparation_history/BUILD_ATTEMPT_02_FAILURE.json','preparation_history/CONTROL_COMPOSITION_FINDING.json']))
report=dict(schema=187,status='PASS_CURRENT_DISABLED_PREPARATION_DATA' if all(x['pass'] for x in records) else 'FAIL_CURRENT_DISABLED_PREPARATION_DATA',
    passed=sum(x['pass'] for x in records),failed=sum(not x['pass'] for x in records),records=records,
    native_runs=0,controller_executions=0,source_peer_suite_reruns=0,accepted_parent_replays=0,
    old_source_closure_suite_reruns=0,physical_materialization_reused_without_rescan=True,
    current_ledger_pending=True,source_only_target=True)
Path(sys.argv[2]).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed','native_runs','controller_executions']}))
raise SystemExit(0 if report['failed']==0 else 1)
