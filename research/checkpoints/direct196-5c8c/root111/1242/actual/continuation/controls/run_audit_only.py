#!/usr/bin/env python3
"""Root-only fourth-audit continuation. Never repeat the three original successes."""
from pathlib import Path
import fcntl,hashlib,json,os,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent.parent
mp=W/'controls/manifest.json'
assert len(sys.argv)==2 and hashlib.sha256(mp.read_bytes()).hexdigest()==sys.argv[1],'exact continuation manifest SHA256 required'
manifest=json.loads(mp.read_bytes())
def frozen():
    for e in manifest['files']:
        p=W/e['relative_path'];b=p.read_bytes()
        assert p.is_file() and not p.is_symlink() and len(b)==e['bytes'] and hashlib.sha256(b).hexdigest()==e['sha256']
    assert hashlib.sha256(mp.read_bytes()).hexdigest()==sys.argv[1]
frozen()
from audit_common import C,MODULE,ACTIONS,L,K,R,SOURCE,AUDIT,OBJECT,u,pin,sha,identity,rec,check_inputs
lock_path=W.parent/'native_lane.lock'
global_lock=lock_path.open('a');fcntl.flock(global_lock,fcntl.LOCK_EX)
original=check_inputs();frozen()
stage=W/'stage';ap=stage/'accepted.json'
assert not ap.exists() and not (stage/'attempts').exists(),'continuation refuses existing execution/acceptance'
O=stage/'attempts'/'BTwelveFourTwoObstruction'/'attempt02_audit_only';O.mkdir(parents=True,exist_ok=False)
(O/'selected_source.lean').write_bytes(SOURCE.read_bytes());(O/'selected_audit.lean').write_bytes(AUDIT.read_bytes())
env=dict(os.environ)
for key in list(env):
    if key.startswith(('GIT_','GITHUB_','ACTIONS_')) or key in ('GH_TOKEN','PYTHONPATH','PYTHONHOME','LEAN_PATH','LEAN_SYSROOT'):env.pop(key,None)
env.update(LEAN_NUM_THREADS='1',LEAN_PATH=str(R/'lib'),LEAN_SYSROOT=str(L.parent.parent),PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',ELAN_TOOLCHAIN=C['runtime']['toolchain'])
env['PATH']=str(L.parent)+':'+env.get('PATH','')
before=pin(OBJECT)
receipt=dict(schema='p196.1242.audit-only-native.v2',status='RUNNING_AUDIT_ONLY',module=MODULE,source=pin(SOURCE),audit=pin(AUDIT),object=before,original_source=original['source'],original_object=original['object'],original_failed_outcome=C['original_outcome'],original_failed_audit_action=original['actions'][3],reused_successful_actions=original['actions'][:3],new_actions=[],actions=original['actions'][:3],all_actions=3,new_actions_executed=0,reused_successful_action_count=3,original_failed_action_replaced_only_in_composite=True,original_failure_unchanged=True,runtime=C['runtime'],limits=C['limits'],control_manifest=pin(mp),contract=pin(W/'controls/config.json'),runner=pin(Path(__file__)),endpoints=C['endpoints'],source_endpoints=original['source_endpoints'],theorem_endpoints=original['theorem_endpoints'],definition_endpoints=original['definition_endpoints'],axioms=original['axioms'],full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,accepted_dependency_compilations=0,accepted_dependency_replays=0,original_successful_gate_reruns=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,p196_status='UNDECIDED',native_lock=str(lock_path),broader_integration='PENDING')
def save():u.atomic(O/'outcome.json',receipt)
save()
try:
    frozen();check_inputs();assert pin(OBJECT)==before
    action=u.run('full-type-audit',[str(L),'-j1','-DwarningAsError=true',C['ram_audit_path']],O,env,R/'sources',wall=1200)
    receipt['new_actions']=[action];receipt['new_actions_executed']=1;save()
    assert action['status']=='passed' and action['exit_code']==0 and not action['wall_timeout'],('full-type-audit',action['log'])
    assert u.audit_axioms(Path(action['log']).read_text(),C['endpoints'])==original['axioms']
    assert pin(OBJECT)==before and identity(before)==identity(original['object'])
    frozen();check_inputs()
    receipt.update(status='SCOPED_RESEARCH_ACCEPTANCE',actions=original['actions'][:3]+[action],all_actions=4,successful_proof_actions=4,completed_utc=u.utc(),action_evidence=[dict(origin='ORIGINAL_PASSED_GATE',original_outcome=C['original_outcome'],ordinal=i+1,record=C['original_action_files'][i]['record'],log=C['original_action_files'][i]['log']) for i in range(3)]+[dict(origin='NEW_RETRIED_UNCHANGED_FULL_TYPE_AUDIT',ordinal=4,record=pin(O/'full-type-audit.json'),log=pin(Path(action['log'])))])
    save()
    accepted={MODULE:dict(source=receipt['source'],audit=receipt['audit'],object=receipt['object'],outcome=str(O/'outcome.json'),full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,axioms=receipt['axioms'],acceptance_basis='THREE_ORIGINAL_PASSES_PLUS_ONE_UNCHANGED_FULL_TYPE_AUDIT',new_actions=1,reused_successful_actions=3,original_failed_outcome=C['original_outcome'])}
    with (stage/'accepted_fresh.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX);assert not ap.exists();u.atomic(ap,accepted)
    u.atomic(stage/'completion.json',dict(status='SCOPED_RESEARCH_ACCEPTANCE',targets=[MODULE],full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,successful_proof_actions=4,new_proof_actions=1,reused_original_successful_actions=3,original_failed_outcome=C['original_outcome'],original_failure_unchanged=True,accepted_registry=pin(ap),control_manifest=pin(mp),accepted_dependency_compilations=0,accepted_dependency_replays=0,original_successful_gate_reruns=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,p196_status='UNDECIDED'))
except BaseException as e:
    receipt.update(status='AUDIT_ONLY_FAILED_PRESERVED',error=repr(e),completed_utc=u.utc());save();raise
print(json.dumps(dict(module=MODULE,status=receipt['status'],new_actions=1,reused_successes=3,outcome=pin(O/'outcome.json'),object=pin(OBJECT),accepted_registry=pin(ap)),indent=2))
