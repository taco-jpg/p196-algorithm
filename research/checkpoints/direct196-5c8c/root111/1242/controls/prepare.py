#!/usr/bin/env python3
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent;H=W.parent/'root108-twelve-four-two-native-v1';T=W.parent/'root96-four-four-audit-only-v2';A=Path('/dev/shm/p196-5c8c-root110-1242-audit-v2')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def cp(p,rel):
 b=Path(p).read_bytes();q=W/rel;q.parent.mkdir(parents=True,exist_ok=True)
 if q.exists():assert q.read_bytes()==b
 else:q.write_bytes(b)
 return dict(relative_path=rel,**pin(b))
hc=json.loads((H/'controls/config.json').read_bytes());t=hc['targets'][0];n=t['module'];attempt=H/'stage/attempts'/n.rsplit('.',1)[1]/'attempt01';o=json.loads((attempt/'outcome.json').read_bytes())
assert o['status']=='FAILED_PRESERVED' and [a['status'] for a in o['actions']]==['passed','passed','passed','failed']
assert [a['exit_code'] for a in o['actions']]==[0,0,0,-9] and [a['wall_timeout'] for a in o['actions']]==[False,False,False,True] and (attempt/'full-type-audit.log').read_bytes()==b''
c=dict(schema='p196.1242.audit-only-continuation.v2',status='PREPARED_NO_NATIVE',execution_owner='/root',control_author='/root/lean_environment',module=n,original_context=str(H),runtime=hc['runtime'],limits=hc['limits'],allowed_axioms=hc['allowed_axioms'],historical_boundaries=hc['historical_boundaries'],native_action_names=['full-type-audit'],reused_action_names=[a['name'] for a in o['actions'][:3]],new_planned_native_actions=1,successful_original_actions_reused=3,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,endpoints=o['endpoints'],source_changed=False,audit_changed=False,provider_source_object_bytes_changed=False,original_failure_cause='UNDETERMINED_EMPTY_LOG_WALL_TIMEOUT_NO_LEAN_DIAGNOSTIC',ram_audit_root=str(A),ram_audit_path=str(A/'selected_audit.lean'),original_source_locator=o['source'],original_object_locator=o['object'],object=o['object'])
c['source']=cp(Path(o['source']['path']),'sources/P196/Direct196Overflow/BTwelveFourTwoObstruction.lean');c['selected_audit']=cp(Path(o['audit']['path']),'audits/BTwelveFourTwoObstruction.full1.audit.lean');c['original_audit']=cp(attempt/'selected_audit.lean','input/original_attempt/selected_audit.lean');c['original_outcome']=cp(attempt/'outcome.json','input/original_attempt/outcome.json');c['original_manifest']=cp(H/'controls/manifest.json','input/original_manifest.json');c['original_config']=cp(H/'controls/config.json','input/original_config.json');c['original_runner']=cp(H/'controls/run_twelve_four_two.py','input/original_runner.py')
c['original_action_files']=[]
for action in o['actions']:
 name=action['name'];c['original_action_files'].append(dict(name=name,record=cp(attempt/(name+'.json'),'input/original_attempt/'+name+'.json'),log=cp(attempt/(name+'.log'),'input/original_attempt/'+name+'.log')))
cp(attempt/'selected_source.lean','input/original_attempt/selected_source.lean');cp(attempt/'ImportedAudit.lean','input/original_attempt/ImportedAudit.lean');c['utility']=cp(H/'controls/reference_gate_utility.py','controls/reference_gate_utility.py')
for name in ['audit_common.py','run_audit_only.py']:cp(T/'controls'/name,'reference/'+name)
assert pin(Path(o['object']['path']).read_bytes())=={k:o['object'][k] for k in ('bytes','sha256','git_blob')}
assert not A.exists();A.mkdir(mode=0o700);(A/'selected_audit.lean').write_bytes((W/c['selected_audit']['relative_path']).read_bytes())
(W/'controls/config.json').write_text(json.dumps(c,indent=2)+'\n')
print(json.dumps(dict(status='PREPARED_NO_NATIVE',new_planned_actions=1,reused_successful_actions=3,object=o['object'],original_outcome=c['original_outcome'],ram_audit=str(A/'selected_audit.lean'))))
