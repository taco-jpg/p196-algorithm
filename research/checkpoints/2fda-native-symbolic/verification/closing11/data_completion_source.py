"""One data-only completion of Closing11's omitted final postcondition.
No project helper, controller, compiler, checker, audit, solver or query runs.
Original output is read-only; written files remain in a new owned directory.
"""
from pathlib import Path
from datetime import datetime, timezone
import base64
import hashlib
import json
import os
import re
import shutil
import sys
import traceback
import zlib
sys.dont_write_bytecode=True
ROOT=Path('/workspace/scratch/2fda1e9ac317')
ORIGINAL=ROOT/'recovered_after_checkpoint16/native_closing11_attempt01'
DEST=ROOT/'cap_analysis/postcondition_completions/closing11_attempt01'
MIN_FREE=64*1024**2

def validate():
    BASE=Path('/workspace/scratch/2fda1e9ac317')
    REC=BASE/'recovered_after_checkpoint16'
    CONTROLS=REC/'root_closing11/controls'
    OUT=REC/'native_closing11_attempt01'
    def sha(b): return hashlib.sha256(b).hexdigest()
    def raw(path): return path.read_bytes()
    def parsed(path): return json.loads(raw(path))
    plan_raw=raw(CONTROLS/'native_plan.json');plan=json.loads(plan_raw)
    assert sha(plan_raw)=='e1b9f21cf8ea4b2416b0a7e1d3a78e58783daf1373db904c0eb933d1c753c44f'
    assert sha(raw(CONTROLS/'native_gate.py'))=='4fa8dc82d83f62adfed9b42b7352e3d75fecc1da3c7497477d95514bdbbc892f'
    master_raw=raw(OUT/'strict-object-verification.json');master=json.loads(master_raw)
    assert sha(master_raw)=='19874471f0217be5ae954b76378a395f8232a7abbd59cca98ab7fc235440af91'
    target_raw=raw(OUT/'target-0.json');target=json.loads(target_raw)
    assert sha(target_raw)=='4cd6a83f7d93ffdd238f017a778024609d876f67fe41e83d7114a72fb9c94482'
    name=plan['target_order'][0];binding=plan['targets'][name]
    assert name=='P196.NeutralNineCap.EightBulkClosingThreeTail'
    assert master['status']=='failed' and master['completed_targets']==[]
    assert master['targets']=={name:target} and target['status']=='failed'
    assert target['stage']=='imported_endpoint_audit'
    assert master['error']==target['error']=="AssertionError('Insufficient evidence reserve')"
    assert master['blocked_targets']==plan['target_order'][1:]
    assert master['source_plan_sha256']==sha(plan_raw) and master['controller_sha256']==plan['controller_sha256']
    assert master['exact_existing_pair_count']==258
    assert target['completed_predecessors']==[] and target['predecessor_objects']=={}
    assert target['endpoints']==binding['endpoints'] and len(binding['endpoints'])==3
    assert target['source_sha256']==binding['source_sha256']=='691869c1c0f195476e621160624c8c306561c1943ec4aee6d3734b8333b2e188'
    assert target['object_sha256']=='4e024e4b92e0a3cba1fffc6a3d588339497bbd189c9f8b602270753b85224d35'
    assert target['object_unchanged_after_replay'] is True
    for key in ('source_unchanged','object_unchanged','strict_object_and_replayed_object_identical'):
        assert key not in target
    manifest_raw=raw(OUT/'artifact_files.json');manifest=json.loads(manifest_raw)
    assert sha(manifest_raw)=='913f5046ebc04c05e07f0c6068031cd98337b35e98a833cc5571e7ebe109343e'
    assert len(manifest)==590
    assert {p.relative_to(OUT).as_posix() for p in OUT.rglob('*') if p.is_file()}==set(manifest)|{'artifact_files.json'}
    manifest_checks=[]
    for rel,wanted in manifest.items():
        p=OUT/rel;b=raw(p);assert sha(b)==wanted,rel
        manifest_checks.append(dict(path=rel,bytes=len(b),sha256=wanted))
    assert raw(OUT/'native_plan.json')==plan_raw

    frozen_raw=raw(REC/'root_closing11/controls_packet.json')
    assert sha(frozen_raw)=='80867826b970cc44a94a22897c48bcfbcf93e0538d0e9c170a6cbee639dcdbdc'
    frozen=json.loads(frozen_raw);assert len(frozen['files'])==186
    for rel,e in frozen['files'].items():
        b=zlib.decompress(base64.b64decode(e['body'],validate=True))
        assert len(b)==e['bytes'] and sha(b)==e['sha256'] and raw(CONTROLS/rel)==b

    actions=[];stage_checks=[]
    for key,stem in [('build','strict-build-0'),('replay','official-same-object-replay-0'),('endpoint_audit','audit-imported-endpoints-0')]:
        r=target[key];assert parsed(OUT/(stem+'.json'))==r
        assert r['name']==stem and r['status']=='passed' and r['exit_code']==0 and not r['wall_timeout']
        assert r['cpu_affinity']==[0] and r['LEAN_NUM_THREADS']=='1'
        assert r['cpu_limit_seconds']==1200 and r['wall_limit_seconds']==1210 and r['address_space_limit_bytes']==8*1024**3
        assert r['LEAN_PATH']==str(OUT/'payload/lib') and r['cwd']==str(OUT/'payload/sources')
        log=raw(OUT/(stem+'.log'));assert sha(log)==r['log_sha256']
        if key!='replay':
            matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log.decode(),re.S)
            axioms={e:[a.strip() for a in names.split(',') if a.strip()] for e,names in matches}
            assert len(matches)==3 and list(axioms)==binding['endpoints']
            assert axioms==target['axioms']==target['build_axioms']
            assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in axioms.values())
            remaining=re.sub(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",'',log.decode(),flags=re.S)
            assert not remaining.strip()
        else: assert log==b''
        actions.append(r);stage_checks.append(dict(stage=key,receipt_sha256=sha(raw(OUT/(stem+'.json'))),log_sha256=sha(log),result=r))
    assert master['actions']==actions
    assert target['build']['command']==[plan['compiler_path'],'-j1','-DwarningAsError=true','-o',target['object'],target['source']]
    assert target['replay']['command']==[plan['checker_path'],name]
    assert target['endpoint_audit']['command']==[plan['compiler_path'],'-j1','-DwarningAsError=true',str(OUT/'AuditTarget0.lean')]
    audit=('import '+name+'\n'+''.join('#print axioms '+e+'\n' for e in binding['endpoints'])).encode()
    assert raw(OUT/'AuditTarget0.lean')==audit and sha(audit)==target['audit_source_sha256']

    input_checks=[]
    prefix_roots=[('closing08_accepted_prefix','closing08_input_reuse_root'),('closing04_accepted_prefix','closing04_input_reuse_root'),('closing03_accepted_prefix','closing03_input_reuse_root'),('historical_moving_accepted_prefix','historical_moving_input_reuse_root')]
    for n,b in plan['modules'].items():
        root=Path(plan['accepted_input_reuse_root'])
        for prefix,key in prefix_roots:
            if n in {x['module'] for x in plan[prefix]}:
                root=Path(plan[key]);break
        for kind in ('source','object'):
            q=OUT/'payload'/b[kind];original=root/b[kind];data=raw(q)
            assert sha(data)==b[kind+'_sha256']
            assert not original.is_symlink() and not q.is_symlink()
            assert os.path.samefile(q,original) and q.stat().st_mode&0o222==0
            input_checks.append(dict(module=n,kind=kind,path=str(q),original_path=str(original),sha256=sha(data),readonly_same_inode=True))
    assert len(input_checks)==516
    target_checks=[]
    for n,b in plan['targets'].items():
        q=OUT/'payload'/b['source'];data=raw(q)
        assert sha(data)==b['source_sha256'] and data==raw(CONTROLS/b['control_source'])
        o=OUT/'payload'/b['object']
        if n==name:
            assert o.is_file() and sha(raw(o))==target['object_sha256'] and o.stat().st_mode&0o222==0
        else: assert not o.exists()
        target_checks.append(dict(module=n,source_sha256=sha(data),object_present=o.exists()))
    expected={b['object'] for b in plan['modules'].values()}|{binding['object']}
    actual={p.relative_to(OUT/'payload').as_posix() for p in (OUT/'payload/lib').rglob('*.olean')}
    assert actual==expected and len(actual)==259
    runtime=[]
    for kind in ('compiler','checker'):
        q=Path(plan[kind+'_path']);assert sha(raw(q))==plan[kind+'_sha256']
        runtime.append(dict(kind=kind,path=str(q),sha256=sha(raw(q))))
    assert raw(OUT/'strict-object-verification.json')==master_raw and raw(OUT/'target-0.json')==target_raw and raw(OUT/'artifact_files.json')==manifest_raw
    result=dict(schema='p196.cap_analysis.closing11.original_failed_gate_secondary.v1',
        status='ORIGINAL_FAILED_THREE_STAGES_PASS_POSTCONDITION_PENDING',reviewer='cap_analysis',
        original_status_preserved='failed',original_completed_targets=[],acceptance_delta=0,
        original_output=str(OUT),master_sha256=sha(master_raw),target_receipt_sha256=sha(target_raw),
        manifest_sha256=sha(manifest_raw),frozen_packet_sha256=sha(frozen_raw),
        plan_sha256=sha(plan_raw),controller_sha256=plan['controller_sha256'],
        target=dict(module=name,source_sha256=binding['source_sha256'],object_sha256=target['object_sha256'],
            object_bytes=(OUT/'payload'/binding['object']).stat().st_size,endpoints=binding['endpoints'],axioms=target['axioms']),
        stage_checks=stage_checks,original_manifest=manifest_checks,input_checks=input_checks,target_checks=target_checks,runtime=runtime,
        exact_object_inventory=sorted(actual),free_space_at_read=shutil.disk_usage(OUT).free,reserve_requirement=plan['min_free_output_bytes'],
        failure=dict(error=master['error'],traceback=master['traceback'],source_error_observed=False,
            observation='The first assertion of the post-imported-audit input guard failed. The utility had already validated the returned imported audit and its axioms; later postcondition checks and completion flags did not run.'),
        completion_suitability='A separate reviewed data-only completion may re-establish every omitted postcondition and restored storage reserve while binding these exact original receipts/object. It must not rewrite the original failed master/target or invoke any proof stage. This evidence review itself adds no accepted pair.',
        execution=dict(data_only=True,original_files_unchanged=True,controller_helper_compiler_checker_audit_query_invocations=0))

    external_checks=[]
    external_pins=[('artifact',plan['artifact'])]+[('ordinary_chain_'+str(i+1),x) for i,x in enumerate(plan['native_prefix_chain'])]
    external_pins += [(key,plan[key]) for key in ('width7_supplement','audit_completion_supplement','historical_moving_supplement','closing03_supplement','closing04_supplement','closing08_supplement')]
    for label,pin in external_pins:
        path=Path(pin['path']);data=raw(path)
        assert sha(data)==pin['sha256'],label
        if 'bytes' in pin:assert len(data)==pin['bytes'],label
        external_checks.append(dict(label=label,path=str(path),sha256=sha(data),bytes=len(data)))
    for rel,wanted in manifest.items():assert sha(raw(OUT/rel))==wanted,rel
    assert sha(raw(OUT/'artifact_files.json'))==sha(manifest_raw)
    for rel,e in frozen['files'].items():assert sha(raw(CONTROLS/rel))==e['sha256'],rel
    for r in external_checks:assert sha(raw(Path(r['path'])))==r['sha256'],r['label']
    for r in input_checks:
        q=Path(r['path']);original=Path(r['original_path'])
        assert sha(raw(q))==r['sha256'] and not q.is_symlink() and not original.is_symlink()
        assert os.path.samefile(q,original) and q.stat().st_mode&0o222==0
    for r in runtime:assert sha(raw(Path(r['path'])))==r['sha256']
    assert {p.relative_to(OUT/'payload').as_posix() for p in (OUT/'payload/lib').rglob('*.olean')}==expected
    assert raw(OUT/'strict-object-verification.json')==master_raw and raw(OUT/'target-0.json')==target_raw
    result.update(schema='p196.closing11.separate_data_postcondition_completion.v1',
        status='DATA_POSTCONDITION_COMPLETION_PASS',acceptance_delta=1,accepted_endpoint_count=3,
        original_gate_status='FAILED_UNCHANGED',original_gate_completed_targets=[],
        accepted_input_pairs=258,resulting_own_pairs=259,
        classification='SEPARATE_POSTCONDITION_COMPLETION_USING_ORIGINAL_THREE_STRICT_STAGES',
        omitted_postconditions_now_verified=True,exact_current_object_matches_original_compiled_replayed_audited_object=True,
        frozen_controls_count=186,frozen_controls=[dict(path=n,sha256=e['sha256'],bytes=e['bytes']) for n,e in frozen['files'].items()],
        external_frozen_inputs=external_checks,all_inputs_and_external_pins_rehashed_after_validation=True,
        original_secondary_review=dict(blob='f7634a3477fc225de9b8dd999cba44ddae712957',sha256='82f831e26ba425591f9e307688336634aaba13f6398ce4a850f2b8f53178174b'),
        source_unchanged_after_original_stages=True,object_unchanged_after_original_stages=True,
        strict_object_and_original_replayed_object_identical=True,
        all_eight_later_targets_remain_blocked=True,
        new_stage_invocations=0,original_files_rewritten=False,
        completion_suitability='Every previously omitted input/object/source/runtime/control postcondition is now verified by data-only reads. Original failed master and target bytes are preserved. This separate record adds one accepted pair only after its final reserve/outcome guard succeeds.')
    return result

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_once(path,data):
    with path.open('xb') as f:
        f.write(data);f.flush();os.fsync(f.fileno())
    path.chmod(0o444)

def main():
    assert __debug__ and len(sys.argv)==1
    assert not DEST.exists() and not DEST.is_symlink(), 'Never repeat or overwrite this completion'
    start_free=shutil.disk_usage(ORIGINAL).free
    assert start_free>=MIN_FREE, 'Original output volume lacks evidence reserve'
    DEST.parent.mkdir(parents=True,exist_ok=True)
    assert os.stat(ORIGINAL).st_dev==os.stat(DEST.parent).st_dev
    DEST.mkdir()
    source=Path(__file__).read_bytes()
    write_once(DEST/'data_completion_source.py',source)
    invocation={'schema':'p196.closing11.data_postcondition_invocation.v1','status':'STARTED_DATA_ONLY',
        'started_utc':datetime.now(timezone.utc).isoformat(),'source_sha256':digest(source),
        'original_output':str(ORIGINAL),'destination':str(DEST),'free_bytes_at_start':start_free,
        'min_free_bytes':MIN_FREE,'helper_controller_compiler_checker_audit_query_invocations':0}
    write_once(DEST/'invocation.json',(json.dumps(invocation,indent=2)+'\n').encode())
    try:
        record=validate()
        end_free=shutil.disk_usage(ORIGINAL).free
        assert end_free>=MIN_FREE
        assert Path(__file__).read_bytes()==source
        record['data_completion_controller_sha256']=digest(source)
        record['started_utc']=invocation['started_utc']
        record['completed_validation_utc']=datetime.now(timezone.utc).isoformat()
        record['free_bytes_at_start']=start_free
        record['free_bytes_at_end_of_validation']=end_free
        record['reserve_required_at_start_and_end']=MIN_FREE
        record['finalization_required']='Acceptance requires outcome.json status PASS with the exact completion_sha256, a successfully observed process exit0, and absence of failure.json. Any failure.json invalidates all provisional PASS labels.'
        encoded=(json.dumps(record,indent=2)+'\n').encode()
        assert end_free-len(encoded)-8192>=MIN_FREE
        write_once(DEST/'completion.json',encoded)
        final_free=shutil.disk_usage(ORIGINAL).free
        assert final_free>=MIN_FREE
        assert digest((DEST/'completion.json').read_bytes())==digest(encoded)
        assert hashlib.sha256((ORIGINAL/'strict-object-verification.json').read_bytes()).hexdigest()==record['master_sha256']
        assert hashlib.sha256((ORIGINAL/'target-0.json').read_bytes()).hexdigest()==record['target_receipt_sha256']
        outcome={'schema':'p196.closing11.data_postcondition_outcome.v1','status':'PASS',
            'completion_sha256':digest(encoded),'completion_bytes':len(encoded),
            'source_sha256':digest(source),'original_master_sha256':record['master_sha256'],
            'original_target_sha256':record['target_receipt_sha256'],'original_status_preserved':'failed',
            'original_completed_targets':[],'separate_accepted_pair_additions':1,'accepted_endpoint_additions':3,
            'free_bytes_after_completion_persistence':final_free,'min_free_bytes':MIN_FREE,
            'acceptance_requires_observed_process_exit_code':0,
            'acceptance_requires_failure_json_absent':True,
            'proof_replay_audit_query_invocations':0,'completed_utc':datetime.now(timezone.utc).isoformat()}
        outcome_bytes=(json.dumps(outcome,indent=2)+'\n').encode()
        assert final_free-len(outcome_bytes)>=MIN_FREE
        write_once(DEST/'outcome.json',outcome_bytes)
        assert shutil.disk_usage(ORIGINAL).free>=MIN_FREE
        print(json.dumps({'status':'PASS','directory':str(DEST),'completion_sha256':digest(encoded),
            'completion_bytes':len(encoded),'outcome_sha256':digest(outcome_bytes),
            'separate_accepted_pair_additions':1,'proof_stage_invocations':0},indent=2))
    except BaseException as error:
        failure={'schema':'p196.closing11.data_postcondition_outcome.v1','status':'FAILED',
            'error':repr(error),'traceback':traceback.format_exc(),'acceptance_delta':0,
            'original_output_rewritten':False,'proof_stage_invocations':0}
        path=DEST/'failure.json'
        if not path.exists():write_once(path,(json.dumps(failure,indent=2)+'\n').encode())
        raise

if __name__=='__main__':
    main()
