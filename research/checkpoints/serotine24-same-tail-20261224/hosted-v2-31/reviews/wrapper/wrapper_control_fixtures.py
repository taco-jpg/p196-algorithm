#!/usr/bin/env python3
"""In-memory wrapper fixtures; no synthetic native receipts or authorization.

Popen is blocked. Gate doubles test supervisor control flow only; they grant
no credit to native correctness or the original acceptance engine. The actual
223 controller is separately hash-checked and imported without calling main.
"""
import contextlib, copy, hashlib, io, json, os, subprocess
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
HOST = Path('/tmp/p196-r24-hosted/host_runner.py')
CORE = Path('/workspace/scratch/ee28969dc423/evidence/continuation_v2_gate/gate.py')
HOST_SHA = 'b1dcb5e9ad26c01637c1f460ad35382e74f531892d284fba461e8828ffc2d633'
CORE_SHA = '223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(HOST) == HOST_SHA and sha(CORE) == CORE_SHA
namespace = {'__name__':'wrapper_fixture_only','__file__':str(HOST)}
attempts, results = [], []
def blocked(*a,**kw):
    attempts.append(a); raise AssertionError('Subprocess creation prohibited in review.')

with patch.object(subprocess,'Popen',blocked):
    exec(compile(HOST.read_bytes(),str(HOST),'exec'),namespace)
    real = namespace['load_gate']()
    for name in ['run_stage','verify_completion','verify_success','accepted_stage','stage_remaining']:
        assert getattr(real,name).__code__.co_filename == str(CORE)
    assert real.LIMITS == namespace['LIMITS']
    symbols = ['fixture.endpoint.'+str(i) for i in range(31)]
    base_config = {'target':{'endpoints':symbols,'object':'/in-memory-only/new.olean'}}
    specs = real.stage_specs(base_config)
    assert len(specs) == 13
    namespace['OUT'] = Path('/in-memory-only/gate')
    namespace['check_manifest'] = lambda p: {'fixture_only':True}
    namespace['authorization'] = lambda a,m: {'slot_receipt':'FIXTURE_ONLY_NO_ACTUAL_SLOT'}
    namespace['sha'] = lambda p: 'fixture-object-A'
    env = {'GITHUB_SHA':'FIXTURE','GITHUB_RUN_ID':'FIXTURE','GITHUB_RUN_ATTEMPT':'FIXTURE'}

    def accepted(stage, obj='fixture-object-A'):
        return Path('/in-memory-only/accepted/'+stage+'/final.json'), {'object_sha256':obj}

    def gate_double(rows=None, fail_run=False, fail_verify=False):
        config, saved, calls = copy.deepcopy(base_config), {}, []
        def save(p,v):
            calls.append(('save',Path(p).name)); saved[str(p)] = copy.deepcopy(v)
        def run(config,stage,symbols,slot):
            calls.append(('run_stage',stage))
            if stage in (rows or {}):
                calls.append(('reuse_promotion',stage))
                return str(rows[stage][0])
            if fail_run: raise RuntimeError('fixture: incomplete original stage')
            p = '/in-memory-only/'+stage+'/final.json'
            config['_stage_completions']={p:{'fixture_only':True,'observed_monotonic':1.0}}
            return p
        def verify(config,p,stage,symbols,inputs):
            calls.append(('verify_success',stage))
            if fail_verify: raise RuntimeError('fixture: no timely completion observation')
        gate = SimpleNamespace(SCHEMA=real.SCHEMA,
            lock_controller=lambda:contextlib.nullcontext(),
            prepare=lambda:({'blockers':[],'bridge_gate':{'status':'PASS'},'independent_delta_review':{'status':'PASS'}},config,{}),
            stage_specs=real.stage_specs,state_check=lambda c,i:dict(rows or {}),
            slot_reference=lambda s:{'reference':s},numbered=lambda p:Path('/in-memory-only/invocations/attempt001'),
            json_sha=real.json_sha,save=save,run_stage=run,verify_success=verify,input_snapshot=lambda c:{})
        return gate,saved,calls

    def stage_case(name,index,rows=None,fail_run=False,fail_verify=False,reject=False):
        gate,saved,calls=gate_double(rows,fail_run,fail_verify)
        namespace['load_gate']=lambda:gate
        error=None
        with patch.dict(os.environ,env),contextlib.redirect_stdout(io.StringIO()):
            try: namespace['execute_stage'](index,Path('/fixture/manifest'),Path('/fixture/auth'))
            except RuntimeError as e: error=str(e)
        assert bool(error)==reject,(name,error)
        assert not any(v['status']=='FULL_GATE_PASS' for v in saved.values())
        finals=[v for k,v in saved.items() if k.endswith('/final.json')]
        results.append({'case':name,'outcome':'EXPECTED_REJECTION' if error else 'EXPECTED_CONTROL_PATH',
                        'delegations':sum(c[0]=='run_stage' for c in calls),'full_gate_claims':0})
        return finals,saved,calls

    f,s,c=stage_case('new_compile_delegates_once_and_journals_before_recheck',0)
    assert c.count(('run_stage','compile'))==1
    assert c.index(('save','observed-stage-00.json'))<c.index(('verify_success','compile'))
    assert f[0]['status']=='STAGE_COMPLETIONS_OBSERVED' and len(f[0]['stage_completions'])==1
    f,s,c=stage_case('accepted_compile_uses_original_reuse_promotion_and_recheck',0,{'compile':accepted('compile')})
    assert c.count(('run_stage','compile'))==1 and ('reuse_promotion','compile') in c and ('verify_success','compile') in c
    f,s,c=stage_case('replay_rejects_missing_compile',1,reject=True)
    assert not s and not any(x[0]=='run_stage' for x in c)
    f,s,c=stage_case('failed_original_stage_preserves_failure',0,fail_run=True,reject=True)
    assert f[0]['status']=='BLOCKED_OR_FAILED' and not f[0]['stage_completions']
    f,s,c=stage_case('failed_completion_recheck_rejects_stage',0,fail_verify=True,reject=True)
    assert f[0]['status']=='BLOCKED_OR_FAILED'

    def full_case(name,rows,reject):
        gate,saved,calls=gate_double(rows); namespace['load_gate']=lambda:gate; error=None
        with patch.dict(os.environ,env),contextlib.redirect_stdout(io.StringIO()):
            try: namespace['assert_complete'](Path('/fixture/manifest'),Path('/fixture/auth'))
            except RuntimeError as e: error=str(e)
        assert bool(error)==reject,(name,error)
        assert not any(c[0]=='run_stage' for c in calls)
        results.append({'case':name,'outcome':'EXPECTED_REJECTION' if error else 'EXPECTED_CONTROL_PATH','delegations':0})
        return saved
    all_rows={stage:accepted(stage) for stage,_ in specs}
    assert not full_case('full_gate_rejects_missing_stage',dict(list(all_rows.items())[:-1]),True)
    bad=dict(all_rows);bad['replay']=accepted('replay','fixture-object-B')
    assert not full_case('full_gate_rejects_different_replay_object',bad,True)
    saved=full_case('full_gate_acceptance_requires_all13_same_object_stages',all_rows,False)
    value=next(iter(saved.values()))
    assert value['accepted_stage_count']==len(value['receipts'])==13
    assert value['accepted_compile_stages']==value['accepted_same_object_replay_stages']==1
    assert value['accepted_audit_groups']==11 and value['p196_status']=='UNRESOLVED'
    assert value['separate_six_included'] is False

assert not attempts
report={'status':'PASS','wrapper_sha256':HOST_SHA,'controller_sha256':CORE_SHA,'fixture_count':len(results),
        'fixtures':results,'subprocess_attempts':0,'native_processes_launched':0,
        'synthetic_native_receipts_written':0,'scope':'In-memory wrapper control only; no native, authorization, or original gate proof credit.'}
(HERE/'wrapper_fixture_results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'PASS','fixture_count':len(results),'native_processes_launched':0}))
