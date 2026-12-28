"""Pure current packet DATA checks; no controller/helper/verifier/native execution."""
import ast,hashlib,json,re,sys
from pathlib import Path

def verify_six_packet(packet):
    P=Path(packet);checks=[]
    def add(name,ok):checks.append({'name':name,'passed':bool(ok)})
    def raw(n):return (P/n).read_bytes()
    def text(n):return raw(n).decode()
    def j(n):return json.loads(raw(n))
    def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
    pins=j('gate_pins.json');files=pins['files'];actual={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file()}
    add('complete_file_set',actual==set(files)|{'gate_pins.json'})
    add('no_symlinks',not any(p.is_symlink() for p in P.rglob('*')))
    for n,h in files.items():
        if n=='AUTHOR_DATA_CHECKS.json':continue
        add('pin.'+n,hashlib.sha256(raw(n)).hexdigest()==h)
    body=j('BODY_BINDINGS.json')
    excluded={'gate_pins.json','BODY_BINDINGS.json','AUTHOR_DATA_CHECKS.json'}
    add('body_map_complete',set(body['files'])==actual-excluded)
    for n,spec in body['files'].items():add('body.'+n,fp(raw(n))==spec)
    scope={'accepted_inputs':63,'new_modules':6,'new_endpoints':6,'native_stages':18}
    limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
    add('inactive_scope',pins['enabled'] is False and pins['new_scope']==scope and pins['limits']==limits and len(pins['activation_blockers'])==2)
    req=j('CONTROL_REVIEW_REQUIREMENTS.json');pending=j('INDEPENDENT_CONTROL_REVIEW.json')
    add('pending_genuine_review',pending['status']=='PENDING_GENUINE_INDEPENDENT_SIX_NATIVE63_CONTROL_REVIEW' and pending['approved_scope'] is None)
    add('current_control_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':files['INDEPENDENT_CONTROL_REVIEW.json']})
    add('current_closure_descriptor',pins['closure']=={'file':'accepted_imports.json','sha256':files['accepted_imports.json'],'expected_import_count':63})
    c=text('run_gate.py');tree=ast.parse(c)
    const={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id.isupper()}
    add('exact_code_paths',list(const['CODE'])==req['required_code_paths']==pins['code_paths'])
    add('code_scope_limits',const['SCOPE']==scope and const['LIMITS']==limits and req['required_scope']==scope and req['required_limits']==limits)
    add('exact_runtime',pins['runtime']==const['EXACT_RUNTIME'])
    add('exact_frozen_claim',j('ACTUAL_NATIVE_CLAIM.json')==const['EXACT_CLAIM'] and pins['native_task_fence']==const['NATIVE_FENCE']==1)
    add('exact_route',pins['proposed_branch']==const['BRANCH'] and pins['proposed_workflow']==const['WORKFLOW_PATH'])
    add('exact_targets',pins['targets']==const['EXACT_TARGETS']==j('TARGETS.json')['targets'])
    add('exact_source_authorities',j('SOURCE_CURRENT_BINDINGS.json')['source_authorities']==const['EXACT_AUTHORITIES'])
    native=c[c.index('        def stage(target, stage_name, command, new_object=None):'):c.index('        need(len(record["targets"]) == 6')]
    add('exact3921_native',len(native.encode())==3921 and hashlib.sha256(native.encode()).hexdigest()=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
    early=j('EARLY_DATA_CHECKS.json')
    add('prior138_current_checks_reused',early['status']=='PASS' and early['check_count']==138 and early['failed']==[] and all(x['passed'] for x in early['checks']))
    status=j('EARLY_CODE_STATUS.json')
    for n,spec in status['current_code'].items():add('early_unchanged.'+n,fp(raw(n))==spec)
    add('source_role_disclosure','Uniform' in req['author'] and 'Cap' in req['reviewer'])
    contract=j('ORIGINAL_INPUT_API_CONTRACT.json');v=contract['verifier'];vtext=text(v['file']);vtree=ast.parse(vtext)
    add('original_verifier_exact',{k:v[k] for k in ('bytes','sha256','git_blob_sha1','mode')}==fp(raw(v['file'])))
    add('original_verifier_unexecuted',v['executed_by_author'] is False and req['required_original_code']=={'file':v['file'],**fp(raw(v['file']))})
    imports={alias.name for node in ast.walk(vtree) if isinstance(node,ast.Import) for alias in node.names}
    imports|={node.module for node in ast.walk(vtree) if isinstance(node,ast.ImportFrom)}
    add('original_verifier_no_execution_network_imports',imports=={'hashlib','json','re','stat','sys','zipfile','zlib','pathlib'})
    calls=[node for node in ast.walk(vtree) if isinstance(node,ast.Call)]
    add('original_verifier_no_exec_eval',not any(isinstance(x.func,ast.Name) and x.func.id in ('eval','exec','compile','__import__') for x in calls))
    add('original_verifier_entry',any(isinstance(n,ast.FunctionDef) and n.name=='verify_saved_six_original' for n in vtree.body))
    add('original_artifact_one_only',contract['acquisition_plan']=={'owner':'Root64 / bowen','method':'saved complete original artifact','provider_log_requests':0,'provider_artifact_requests':1,'compact_decoder_invocations':0,'verifier_invocations':1,'actual_counts_before_activation':0})
    add('original_scope',contract['scope']==scope and contract['limits']==limits and contract['source_audit_pairs']==6 and contract['required_original_members']==39)
    projection=j('CURRENT_PROJECTION_CONTRACT.json')
    add('original_receipt_schema',projection['receipt_schema']==pins['schema']+'-receipt' and projection['receipt_schema'].endswith('-receipt'))
    add('original_target_counts',len(projection['allowed_new_objects'])==6 and len(projection['expected_paths'])==39)
    add('original_full_archive_checks',all(s in vtext for s in ['export.complete_inventory','archive.member_integrity.','bootstrap.complete_packet','run.exact18_stages']))
    add('original_full_types',all(s in vtext for s in ['complete_source_type','complete_literal_audit_type','original_binders','original_premises','original_conclusion_implications']))
    add('original_runtime_checks',all(s in vtext for s in ['runtime.before','runtime.after','actual_entries','5151','declared_records','5145']))
    ledger=j('ORIGINAL_ACQUISITION_LEDGER.json')
    add('all_new_counts_zero',all(ledger[k]==0 for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']))
    add('all_new_actuals_null',all(ledger[k] is None for k in ['actual_head','actual_run','actual_job','new_objects']))
    add('prior_failure_history',j('PREPARATION_HISTORY.json')['local_runtime_failed_transfers']==2 and j('PREPARATION_HISTORY.json')['third_local_runtime_attempt'] is False)
    add('no_host_runtime_substitute',j('PREPARATION_HISTORY.json')['host_substitutes_used'] is False and j('PREPARATION_HISTORY.json')['borrowed_runtime_mutated'] is False)
    add('accepted63_actual',contract['expected_snapshot']==j('authority/accepted63/ACCEPTED63_OBJECTS.json')['objects'] and len(contract['expected_snapshot'])==63)
    add('recipe_complete',j('AUTHOR_DATA_INPUT_RECIPE.json')['paths']==sorted(actual-{'AUTHOR_DATA_INPUT_RECIPE.json','AUTHOR_DATA_CHECKS.json'}))
    add('finalization_unchanged_other_bytes',j('FINALIZATION_CONTRACT.json')['all_other_packet_bytes_unchanged'] is True)
    failed=[r for r in checks if not r['passed']]
    return {'schema':1,'status':'PASS' if not failed else 'FAIL','check_count':len(checks),'failed':failed,'checks':checks,
        'historical_exact_current_early_report_reused':{'check_count':138,'failed':0},
        'self_hash_exclusions':['AUTHOR_DATA_CHECKS.json'],'controller_executions':0,'project_helper_executions':0,
        'original_verifier_executions':0,'native_executions':0,'provider_requests':0}

if __name__=='__main__':
    result=verify_six_packet(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'check_count':result['check_count'],'failed':result['failed']}));sys.exit(0 if result['status']=='PASS' else 1)
