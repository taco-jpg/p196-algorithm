"""Complete only the lost imported audit of the original compiled/replayed object.

The original native11 invocation, its incomplete files, source, and object are
read-only evidence. No original receipt is repaired or replaced. No source is
recompiled and no official replay is repeated. The original audit was invoked;
its exit status and output were lost to ENOSPC and remain UNKNOWN.
"""
from pathlib import Path
import hashlib, importlib.util, json, os, shutil, sys, traceback
sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
PLAN = ROOT / 'native11_audit_completion_plan.json'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def main():
    assert __debug__
    assert sha(PLAN) == os.environ['P196_AUDIT_COMPLETION_PLAN_SHA256']
    plan = read(PLAN)
    assert sha(__file__) == plan['controller_sha256']
    out = Path(plan['output'])
    assert not out.exists(), 'Never repeat or overwrite this completion attempt'
    assert shutil.disk_usage(out.parent).free >= 64 * 1024**2
    out.mkdir()
    utility_path = Path(plan['utility_path'])
    assert sha(utility_path) == plan['utility_sha256']
    spec = importlib.util.spec_from_file_location('unchanged_native11_utility', utility_path)
    util = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(util)
    receipt = out / 'completion-receipt.json'
    record = {'schema':'p196-native11-audit-only-completion-v1','status':'preflight_running',
              'plan_sha256':sha(PLAN),'controller_sha256':sha(__file__),
              'original_audit_status':'INVOKED_RETURNED_OUTCOME_LOST_ENOSPC',
              'source_compilations':0,'official_replays':0,'imported_audits':0,
              'query_invocations':0,'original_evidence_modified':False,
              'started_utc':util.utc(),'p196_status':'UNRESOLVED'}
    util.atomic(receipt,record)
    try:
        original = Path(plan['original_gate'])
        payload = original / 'payload'
        original_plan = read(original / 'native_plan.json')
        original_master = read(original / 'strict-object-verification.json')
        target = read(original / 'target-0.json')
        module = plan['module']
        binding = original_plan['targets'][module]
        assert original_plan['target_order'][0] == module
        assert len(original_plan['modules']) == 237
        assert len(original_plan['targets']) == 41
        assert original_master['exact_existing_pair_count'] == 237
        assert original_master['completed_targets'] == []
        assert original_master['targets'][module] == target
        assert target['status'] == 'strict_build_and_replay_pass_audit_pending'
        assert target['stage'] == 'imported_endpoint_audit'
        assert 'endpoint_audit' not in target
        assert target['source_sha256'] == binding['source_sha256'] == plan['source_sha256']
        assert target['object_sha256'] == plan['object_sha256']
        assert target['object_unchanged_after_replay'] is True
        assert target['endpoints'] == binding['endpoints'] == plan['endpoints']
        source, obj = payload / binding['source'], payload / binding['object']
        compiler, checker = Path(original_plan['compiler_path']), Path(original_plan['checker_path'])
        assert str(source) == target['source'] and str(obj) == target['object']
        build, replay = read(original/'strict-build-0.json'), read(original/'official-same-object-replay-0.json')
        assert target['build'] == build and target['replay'] == replay
        assert original_master['actions'] == [build,replay]
        assert build['command'] == [str(compiler),'-j1','-DwarningAsError=true','-o',str(obj),str(source)]
        assert replay['command'] == [str(checker),module]
        for action in [build,replay]:
            assert action['exit_code'] == 0 and action['status'] == 'passed' and not action['wall_timeout']
            assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
            assert action['address_space_limit_bytes'] == 8 * 1024**3
            assert len(action['cpu_affinity']) == 1 and action['LEAN_NUM_THREADS'] == '1'
            assert action['LEAN_PATH'] == str(payload/'lib')
            assert sha(action['log']) == action['log_sha256']
        build_axioms = util.audit_axioms(Path(build['log']).read_text(),plan['endpoints'])
        assert build_axioms == target['build_axioms']
        audit_bytes = ('import '+module+'\n'+''.join('#print axioms '+e+'\n' for e in plan['endpoints'])).encode()
        assert (original/'AuditTarget0.lean').read_bytes() == audit_bytes
        audit = out/'AuditSameObject.lean'
        audit.write_bytes(audit_bytes)
        audit.chmod(0o444)
        expected_objects = {b['object'] for b in original_plan['modules'].values()} | {binding['object']}

        def check_inputs():
            assert sha(PLAN) == os.environ['P196_AUDIT_COMPLETION_PLAN_SHA256']
            assert sha(__file__) == plan['controller_sha256']
            for path,pin in plan['immutable_files'].items():
                assert sha(path) == pin, path
            for b in original_plan['modules'].values():
                for kind in ['source','object']:
                    path=payload/b[kind]
                    assert sha(path)==b[kind+'_sha256']
                    assert path.stat().st_mode & 0o222 == 0
            for b in original_plan['targets'].values():
                assert sha(payload/b['source']) == b['source_sha256']
            assert sha(obj) == plan['object_sha256'] and obj.stat().st_mode & 0o222 == 0
            assert sha(source) == plan['source_sha256']
            actual = {p.relative_to(payload).as_posix() for p in (payload/'lib').rglob('*.olean')}
            assert actual == expected_objects and len(actual) == 238
            assert audit.read_bytes() == audit_bytes

        assert len(os.sched_getaffinity(0)) == 1
        check_inputs()
        record.update(status='fresh_imported_audit_running',module=module,
                      source_sha256=plan['source_sha256'],object_sha256=plan['object_sha256'],
                      endpoints=plan['endpoints'],original_compile=build,original_replay=replay,
                      original_target_receipt_sha256=sha(original/'target-0.json'),
                      original_master_sha256=sha(original/'strict-object-verification.json'),
                      accepted_input_pairs=237,exact_object_inventory=238,
                      audit_source_sha256=sha(audit),imported_audits=1)
        util.atomic(receipt,record)
        env=dict(os.environ,LEAN_PATH=str(payload/'lib'),LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(compiler.parent.parent))
        action=util.run('fresh-imported-audit',[str(compiler),'-j1','-DwarningAsError=true',str(audit)],out,env,payload/'sources')
        record['fresh_endpoint_audit']=action
        util.atomic(receipt,record)
        assert action['status']=='passed' and action['exit_code']==0 and not action['wall_timeout']
        axioms=util.audit_axioms(Path(action['log']).read_text(),plan['endpoints'])
        assert axioms==build_axioms
        check_inputs()
        record.update(status='passed',axioms=axioms,all_original_inputs_unchanged=True,
                      original_compiled_replayed_and_audited_object_identical=True,
                      completed_utc=util.utc())
    except BaseException as error:
        record.update(status='failed',error=repr(error),traceback=traceback.format_exc(),completed_utc=util.utc())
        raise
    finally:
        util.atomic(receipt,record)
        print(json.dumps({'status':record['status'],'receipt':str(receipt),'source_compilations':0,'official_replays':0,'imported_audits':record['imported_audits']}),flush=True)

if __name__=='__main__':
    main()
