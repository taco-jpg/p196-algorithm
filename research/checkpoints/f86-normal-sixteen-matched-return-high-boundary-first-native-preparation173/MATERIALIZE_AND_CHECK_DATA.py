from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, os, stat, time

root=Path(__file__).resolve().parent
def read(name): return json.loads((root/name).read_text())
def pin(path):
    p=Path(path); n=p.stat().st_size
    s=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''): s.update(block); g.update(block)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def dump(name,value): (root/name).write_text(json.dumps(value,indent=2)+'\n')
checks=[]
def need(label,value):
    checks.append({'id':label,'pass':bool(value)})
    if not value: raise AssertionError(label)

report={'schema':1,'status':'PREPARATION_IN_PROGRESS','native_processes_started':0,
        'controller_executions':0,'original_provider_requests':0,
        'checks':checks,'object_reads':[],'runtime_reads':[],'source_reads':[]}
try:
    need('no_prior_materialization_report',not (root/'PHYSICAL_MATERIALIZATION.json').exists())
    need('no_actual_run_or_activation',not any((root/n).exists() for n in ['LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json']))
    inputs=read('INPUT_BINDINGS.json'); plan=read('MATERIALIZATION_PLAN.json')
    delta=read('RUNNER_DELTA.json'); authority=read('PRELAUNCH_AUTHORITY.json')
    claim=read('ACTUAL_NATIVE_CLAIM.json'); history=read('PRIOR_ATTEMPT_HISTORY.json')
    scope=read('PREPARATION_SCOPE.json')
    baseline=(root/'reference/PARENT_RUNNER.py').read_text()
    current=(root/'verify_three_stages.py').read_text()
    ast.parse(baseline); tree=ast.parse(current)
    need('runner_AST_parse_without_execution',isinstance(tree,ast.Module))
    forward=baseline
    for op in delta['operations']:
        need('unique_before_'+op['id'],forward.count(op['before'])==1)
        forward=forward.replace(op['before'],op['after'],1)
    need('whole_forward_twelve_groups',forward==current and len(delta['operations'])==12)
    inverse=current
    for op in reversed(delta['operations']):
        need('unique_after_'+op['id'],inverse.count(op['after'])==1)
        inverse=inverse.replace(op['after'],op['before'],1)
    need('whole_inverse_recovers_checked_runner',inverse==baseline)
    need('runner_current_binding',pin(root/'verify_three_stages.py')==delta['current']['binding'])
    need('runner_baseline_binding',pin(root/'reference/PARENT_RUNNER.py')==delta['baseline']['binding'])
    need('exact_native_claim',authority['task']==claim['task'])
    need('precise_native_tuple',(claim['task']['taskId'],claim['task']['agentNumber'],claim['task']['owner'],claim['task']['fence'])==
         ('p196-f86-normal-sixteen-matched-return-high-boundary-native',468,'bowen',1))
    need('disabled_authority',authority['native_enabled'] is False and authority['root_review_complete'] is False and authority['new_processes_allowed']==0)
    need('separate_source_fence6',authority['source_recurrence_scope_separate']['fence']==6)
    need('new_component_zero_ledger',history['prior_consumed_seconds']=='0' and history['prior_current_candidate_attempts']==0 and history['cost_reset'] is False)
    need('parent_costs_retained',Decimal(history['parent_successful_retry_seconds_included'])+Decimal(history['parent_failed_seconds_included'])==Decimal(history['parent_all_component_seconds_separate'])==Decimal('87.721599706'))
    parent_component=read('reference/PARENT_CHECKED_COMPONENT.json')
    need('parent_saved_three_stage_pass',parent_component['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(parent_component['actual_attempt']['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in parent_component['actual_attempt']['stages']))
    need('parent_cost_report_join',parent_component['costs']['current_component_total_seconds']==history['parent_all_component_seconds_separate'] and parent_component['costs']['prior_current_failure_seconds']==history['parent_failed_seconds_included'])
    peer=read('reference/GENUINE_SOURCE_PUBLICATION_COMPLETE.json')
    for name,descriptor in [('GENUINE_SOURCE_REVIEW.json',peer['main']),('GENUINE_SOURCE_READBACK.json',peer['readback'])]:
        need('whole_'+name,pin(root/'reference'/name)=={k:descriptor[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    need('genuine_current_source_identity',peer['reviewed_source']['commit']==inputs['source_commit']==authority['source_commit']=='89dd5cd6949341b5c2deb294e0caebb3b8405515')
    need('source_readback_identity',peer['reviewed_readback']['commit']==inputs['source_readback']=='18b362f567b7ed0d6300fafb50c8d2053b0bcd68')
    need('current_counts',len(inputs['objects'])==len(plan['links'])==69 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2)
    need('unique_modules_and_paths',len({x['module'] for x in inputs['objects']})==69 and len({x['path'] for x in inputs['objects']})==69)
    need('sole_added_checked_object',plan['links'][-1]['kind']=='sole_added_checked_parent' and inputs['objects'][-1]['module']=='NormalSixteenMatchedReturnPositiveNext' and inputs['objects'][-1]['binding']==parent_component['object'])
    need('no_target_object',(root/'objects'/ (inputs['module']+'.olean')).exists() is False)
    need('CPU2_available',2 in os.sched_getaffinity(0))
    for link in plan['links']:
        src=Path(link['source']); dst=Path(link['destination'])
        if not src.is_file() or src.is_symlink(): raise AssertionError('nonregular input '+str(src))
        dst.parent.mkdir(parents=True,exist_ok=True)
        if dst.exists(): raise AssertionError('destination already exists '+str(dst))
        if src.stat().st_dev!=dst.parent.stat().st_dev: raise AssertionError('hardlink requires same device '+str(src))
        os.link(src,dst)
        record={'module':link['module'],'source':str(src),'destination':str(dst),'binding':pin(dst),
                'permissions':stat.S_IMODE(dst.stat().st_mode),'same_device_inode':(src.stat().st_dev,src.stat().st_ino)==(dst.stat().st_dev,dst.stat().st_ino)}
        if record['binding']!=link['binding'] or record['permissions']!=link['permissions'] or not record['same_device_inode']: raise AssertionError('object pin '+link['module'])
        report['object_reads'].append(record)
    for row in inputs['runtime_and_standard']:
        p=Path(row['path']); binding=pin(p)
        if binding!={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} or stat.S_IMODE(p.stat().st_mode)!=row['permissions']: raise AssertionError('runtime pin '+str(p))
        report['runtime_reads'].append({'path':str(p),'binding':binding,'permissions':stat.S_IMODE(p.stat().st_mode)})
    for label,row in inputs['sources'].items():
        p=Path(row['path'])
        if pin(p)!=row['binding']: raise AssertionError('source pin '+label)
        p.chmod(row['permissions'])
        record={'label':label,'path':str(p),'binding':row['binding'],'permissions':stat.S_IMODE(p.stat().st_mode)}
        if record['permissions']!=row['permissions']: raise AssertionError('source mode '+label)
        report['source_reads'].append(record)
    source=(root/'source'/inputs['sources']['source']['relative_path']).read_text()
    audit=(root/'source'/inputs['sources']['audit']['relative_path']).read_text()
    need('source_direct_import',[line[7:] for line in source.splitlines() if line.startswith('import ')]==inputs['explicit_imports']==['NormalSixteenMatchedReturnPositiveNext'])
    need('audit_direct_import',[line[7:] for line in audit.splitlines() if line.startswith('import ')]==[inputs['module']])
    need('four_source_axiom_queries',[line[14:] for line in source.splitlines() if line.startswith('#print axioms ')]==scope['public_names'])
    need('four_audit_axiom_queries',[line[14:] for line in audit.splitlines() if line.startswith('#print axioms ')]==['literal_'+name for name in scope['public_names']])
    report.update(status='PASS_DISABLED_CURRENT_PREPARATION',object_count=69,standard_count=1471,runtime_component_count=5,source_count=2,all_hardlinks=True,
                  runner_binding=pin(root/'verify_three_stages.py'),input_binding=pin(root/'INPUT_BINDINGS.json'),history_binding=pin(root/'PRIOR_ATTEMPT_HISTORY.json'),
                  authority_binding=pin(root/'PRELAUNCH_AUTHORITY.json'),claim_binding=pin(root/'ACTUAL_NATIVE_CLAIM.json'),
                  claimed_active_snapshot=claim['task'],live_renewal_or_activation_inferred=False,allowed_cpu_list_observed=sorted(os.sched_getaffinity(0)),
                  completed_unix_ns=time.time_ns(),author_or_parent_native_suites_rerun=False)
except BaseException as exc:
    report.update(status='PREPARATION_FAILED',error={'type':type(exc).__name__,'message':str(exc)})
    dump('PHYSICAL_MATERIALIZATION.json',report)
    raise
dump('PHYSICAL_MATERIALIZATION.json',report)
print(json.dumps({'status':report['status'],'checks':len(checks),'objects':len(report['object_reads']),'runtime':len(report['runtime_reads']),'sources':len(report['source_reads']),'native':0}))
