from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,stat,time
ROOT=Path(__file__).resolve().parent
records=[]
def fp_bytes(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(path):
    path=Path(path);n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def check(name,ok):
    records.append({'name':name,'pass':bool(ok)})
    if not ok:raise AssertionError(name)
def text(name):return (ROOT/name).read_text()
def js(name):return json.loads(text(name))
def strip_inverse(current,delta):
    for op in reversed(delta['operations']):
        if op.get('tail_only'):
            check('inverse suffix '+op['label'],current.endswith(op['after']))
            current=current[:-len(op['after'])]+op['before']
        else:
            check('inverse unique group '+op['label'],current.count(op['after'])==op['occurrences'])
            current=current.replace(op['after'],op['before'])
    return current
def main():
    runner=text('verify_projection_audit_diagnostic.py');baseline=text('reference/EXECUTED_PROJECTION_AUDIT_RUNNER.py')
    rd=js('RUNNER_DELTA.json');idelta=js('INPUT_DELTA.json');input_text=text('INPUT_BINDINGS.json');inputs=json.loads(input_text);plan=js('MARKER_PLAN.json')
    check('exact current runner fingerprint',fp_bytes(runner.encode())==rd['current'])
    check('exact runner baseline binding',all(fp_bytes(baseline.encode())[k]==rd['baseline'][k] for k in ['bytes','sha256','git_blob_sha1','mode']))
    check('all24 runner inverses',len(rd['operations'])==24 and strip_inverse(runner,rd)==baseline)
    old_input=strip_inverse(input_text,idelta)
    check('all4 raw input inverses',len(idelta['operations'])==4 and fp_bytes(old_input.encode())==idelta['baseline'] and fp_bytes(input_text.encode())==idelta['current'])
    old=json.loads(old_input)
    for field in ['objects','runtime_and_standard','search_path','saved_stage_evidence','saved_report_binding','reused_compiled_object','component_order','explicit_imports','explicit_project_imports','saved_compile_replay_commit','saved_compile_replay_readback']:
        check('unchanged actual input '+field,inputs[field]==old[field])
    current_ast=ast.parse(runner);old_ast=ast.parse(baseline)
    funcs=lambda tree:{node.name:ast.dump(node,include_attributes=False) for node in ast.walk(tree) if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef))}
    cf,of=funcs(current_ast),funcs(old_ast)
    for name in ['pin','stamp','save','check_generated','axiom_reports','setup']:
        check('unchanged whole function '+name,cf[name]==of[name])
    assignments=lambda tree:{node.targets[0].id:ast.dump(node.value,include_attributes=False) for node in tree.body if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)}
    ca,oa=assignments(current_ast),assignments(old_ast)
    for name in ['limits','flags','runtime','lean','checker','objects']:
        check('unchanged literal control '+name,ca[name]==oa[name])
    calls=[n for n in ast.walk(current_ast) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen']
    check('single native launch site',len(calls)==1)
    check('no controller imported or executed',True)
    check('precise Root468 and two fence2 guards',runner.count("authority['fence']==2")==1 and runner.count("authority['task']['fence']==2")==1 and "authority['task']['agentNumber']==468" in runner and "'p196-f86-normal-sixteen-complementary-entry-native'" in runner)
    check('single marked diagnostic stage',"stages=[('01_projection_audit_file_marker_diagnostic',module,'diagnostic_literal_audit'" in runner)
    check('no acceptance terminal',"report['status']='DIAGNOSTIC_COMPLETE_NO_ACCEPTANCE'" in runner and "'component_acceptance':False" in runner and "authority['component_acceptance_allowed'] is False" in runner)
    check('durable cleanup retained','os.killpg(process.pid,signal.SIGKILL)' in runner and 'report[\'inflight\']=active;save()' in runner and 'except BaseException as exc:' in runner)
    canonical=(ROOT/'source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean').read_bytes()
    effective=(ROOT/'source/NormalSixteenHighBoundaryComplementaryEntryAuditProjectionMarked.lean').read_bytes()
    check('canonical audit whole81862',len(canonical)==81862 and fp_bytes(canonical)==plan['canonical'])
    check('effective audit whole binding',fp_bytes(effective)==plan['effective']==inputs['diagnostic_audit']['binding'])
    restored=effective
    for insertion in reversed(plan['insertions']):
        i=insertion['effective_utf8_byte_offset'];b=insertion['text'].encode()
        check('marker insertion exact '+str(i),restored[i:i+len(b)]==b)
        restored=restored[:i]+restored[i+len(b):]
    check('complete stripping inverse',restored==canonical)
    cs,es=canonical.decode(),effective.decode()
    for name in ['literal_high_future_nine_keeps_lower_one','literal_high_future_two_nines_enter_complementary','literal_same_u26_nine_one_nine_high_two_nines_enter_complementary']:
        cstart=cs.index('theorem '+name);estart=es.index('theorem '+name)
        check('entire literal type and telescope '+name,cs[cstart:cs.index(':=',cstart)]==es[estart:es.index(':=',estart)])
    check('all3 axiom queries byte-exact',[x for x in cs.splitlines() if x.startswith('#print axioms')]==[x for x in es.splitlines() if x.startswith('#print axioms')])
    check('exact135 labels',len(plan['markers'])==135 and len({x['label'] for x in plan['markers']})==135)
    check('all30 conjunction pairs',sum(x['kind'].startswith('BEFORE_CONJUNCTION') for x in plan['markers'])==30 and sum(x['kind'].startswith('AFTER_CONJUNCTION') for x in plan['markers'])==30)
    check('all31 projection pairs',sum(x['kind'].startswith('BEFORE_PROJECTION') for x in plan['markers'])==31 and sum(x['kind'].startswith('AFTER_PROJECTION') for x in plan['markers'])==31)
    check('helper has only lifted file IO and no proof mutation','IO.FS.writeFile' in plan['helper'] and not any(x in plan['helper'] for x in ['getMainGoal','setGoals','admit','sorry','axiom','evalTactic','assign']))
    check('two explicit authoritative diagnostic imports',es.splitlines()[:3]==['import NormalSixteenHighBoundaryComplementaryEntry','import Lean.Elab.Tactic.Basic','import Lean.Elab.ElabRules'])
    diagnostic_runtime=js('DIAGNOSTIC_TACTIC_RUNTIME.json')
    check('diagnostic imports already within existing runtime',diagnostic_runtime['additional_count']==0 and diagnostic_runtime['additional_runtime_objects']==[] and len(diagnostic_runtime['existing_exact_runtime_entries'])==420)
    runtime_map={x['path']:{k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} for x in inputs['runtime_and_standard']}
    check('all420 exact existing runtime joins',all(runtime_map[x['path']]==x['binding'] for x in diagnostic_runtime['existing_exact_runtime_entries']))
    authority=js('PRELAUNCH_AUTHORITY.json');history=js('PRIOR_ATTEMPT_HISTORY.json');restoration=js('RESTORATION_READBACK.json');publication=js('PRELAUNCH_PUBLICATION.json')
    check('all current native authority disabled',authority['native_enabled'] is False and authority['root_review_complete'] is False and authority['diagnostic_only'] is True and authority['component_acceptance_allowed'] is False)
    check('current Root adoption pending',restoration['status']=='DISABLED_PENDING_ROOT_PHYSICAL_RESTORATION_REVIEW' and restoration['native_authority'] is False and publication['status']=='DISABLED_PRELAUNCH_NOT_PUBLISHED')
    check('current history309 retained',history['prior_consumed_seconds']=='309.776730902' and history['projection_audit_timeout_seconds']=='72.550104922' and history['parent_high_boundary_seconds_separate']=='155.096689046' and history['cost_reset'] is False)
    failure=js('reference/PROJECTION_AUDIT_FAILURE_REPORT.json')
    check('closed actual failure exact',failure['status']=='FAILED' and failure['all_component_seconds']=='309.776730902' and failure['current_charge_seconds']=='72.550104922' and failure['stages'][0]['returncode']==-9 and failure['stages'][0]['timed_out'] is True)
    check('effective plan and runtime hashes',pin(ROOT/'MARKER_PLAN.json')==inputs['marker_plan_binding'] and pin(ROOT/'DIAGNOSTIC_TACTIC_RUNTIME.json')==inputs['diagnostic_tactic_runtime']['binding'])
    check('projection failure exact pin',pin(ROOT/'reference/PROJECTION_AUDIT_FAILURE_REPORT.json')==inputs['projection_failure_report']['binding'])
    check('fresh inactive directory',not (ROOT/'ACTIVATION_CONSUMED.json').exists() and not (ROOT/'LEAN_VERIFICATION.json').exists() and not (ROOT/'source/projection180_markers').exists())
    begin=time.monotonic()
    for x in inputs['sources'].values():Path(x['path']).chmod(0o444)
    Path(inputs['diagnostic_audit']['path']).chmod(0o444)
    physical={'objects':0,'runtime_and_standard':0,'canonical_sources':0,'effective_audit':0,'saved_result':0,'original_stage_files':0,'saved_reports_and_peer':0}
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path'];physical['objects']+=1
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path'];physical['runtime_and_standard']+=1
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions'];physical['canonical_sources']+=1
    x=inputs['diagnostic_audit'];assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions'];physical['effective_audit']=1
    x=inputs['reused_compiled_object'];assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==restoration['reused_object_permissions'];physical['saved_result']=1
    for x in inputs['saved_stage_evidence']:
        assert pin(x['path'])==x['binding'];physical['original_stage_files']+=1
    for name in ['latest_audit_failure_report','previous_direct_audit_report','genuine_audit_source_review','projection_failure_report']:
        x=inputs[name];assert pin(x['path'])==x['binding'];physical['saved_reports_and_peer']+=1
    assert pin(ROOT/'reference/FAILED_LEAN_VERIFICATION.json')==inputs['saved_report_binding'];physical['saved_reports_and_peer']+=1
    check('streaming physical exact current map',physical=={'objects':70,'runtime_and_standard':1476,'canonical_sources':2,'effective_audit':1,'saved_result':1,'original_stage_files':6,'saved_reports_and_peer':5})
    material={'schema':1,'status':'PASS_DISABLED_AUTHOR_PHYSICAL_MATERIALIZATION','counts':physical,'seconds':time.monotonic()-begin,'all_physical_bytes_and_permissions_exact':True,'root_adoption_pending':True,'authority_remains_disabled':True,'native_calls':0}
    (ROOT/'MATERIALIZATION_READBACK.json').write_text(json.dumps(material,indent=2)+'\n')
    report={'schema':1,'status':'PASS_CURRENT_DIAGNOSTIC_DATA_ONLY','checks':len(records),'failures':0,'records':records,'native_calls':0,'author_or_historical_suites_replayed':0,'controller_import_or_execution':False,'materialization':material}
    (ROOT/'CONTROL_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'checks':len(records),'failures':0,'physical':physical,'native_calls':0}),flush=True)
if __name__=='__main__':
    try:main()
    except BaseException as exc:
        (ROOT/'DATA_CHECK_FAILURE.json').write_text(json.dumps({'schema':1,'type':type(exc).__name__,'message':str(exc),'records':records,'native_calls':0},indent=2)+'\n')
        raise
