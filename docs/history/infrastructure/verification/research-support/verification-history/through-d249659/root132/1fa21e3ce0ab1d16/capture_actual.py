#!/usr/bin/env python3
"""Capture original6697 timeout evidence; no native action or source edit."""
from pathlib import Path
import hashlib,json
X=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root129-seven-eleven-ten-native-v1')
S=Path('/workspace/library-files/p196-root129-seven-eleven-ten-preparation-5c8c105226cc')
A=W/'stage/attempts/BSevenElevenTenFourthBound/attempt01'
MODULE='P196.Direct196Overflow.BSevenElevenTenFourthBound'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def write(rel,b):
 p=X/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 return pin(b)
def copy(p,rel):return write(rel,p.read_bytes())
C=json.loads((W/'controls/config.json').read_bytes());T=C['targets'][0]
M=json.loads((W/'controls/manifest.json').read_bytes())
assert pin((W/'controls/manifest.json').read_bytes())['sha256']=='03f77a86763306131c019e06c9a4ec9160082b7ab8fe62e5c9e140cf2776f0db'
for p in M['files']:assert pin((W/p['relative_path']).read_bytes())==norm(p)
O=json.loads((A/'outcome.json').read_bytes());assert O['status']=='FAILED_PRESERVED' and O['module']==MODULE
assert O['source']['git_blob']=='bb3ee21b4d5f919a2f7b89d14277bba84e30f79b' and O['audit']['git_blob']=='4f1089b22a3ae9de27e1ab6b9ae2859c4ec9aa79'
for k in ('source','audit'):assert norm(O[k])==norm(T[k])
assert len(O['actions'])==1;a=O['actions'][0]
assert a['name']=='strict-build' and a['status']=='failed' and a['exit_code']==-9 and a['wall_timeout'] is True
assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['cpu_affinity']==[7] and a['LEAN_NUM_THREADS']=='1'
assert json.loads((A/'strict-build.json').read_bytes())==a
log=(A/'strict-build.log').read_bytes();assert log==b'' and hashlib.sha256(log).hexdigest()==a['log_sha256']
assert O['accepted_dependency_compilation'] is False and O['accepted_dependency_replay'] is False
assert not (W/'stage/accepted.json').exists() and not (W/'stage/completion.json').exists()
object_path=Path(C['ram_stage'])/'lib'/(MODULE.replace('.','/')+'.olean')
assert not object_path.exists()
for p in sorted(A.iterdir()):
 if p.is_file():copy(p,'attempt/'+p.name)
for n in ('config.json','manifest.json','run_pair.py','common.py','reference_gate_utility.py'):copy(W/'controls'/n,'context/controls/'+n)
for label,path in [('source',T['source_path']),('audit',T['audit_path'])]:copy(W/path,label+'/'+Path(path).name)
copy(S/'original_invocation.json','invocation/original_invocation.json')
observation=dict(schema='p196.original-session-terminal-observation.v1',session_id=6697,original_tool_exit_code=1,collection='write_stdin_original_session',observed_native_status='FAILED_PRESERVED',invocations=1,tool_stdout_not_reconstructed=True)
write('invocation/terminal_observation.json',(json.dumps(observation,indent=2)+'\n').encode())
index=dict(schema='p196.seven-eleven-ten.original-timeout.v1',status='FAILED_PRESERVED_NO_ACCEPTANCE',original_session=6697,context=str(W),module=MODULE,source=O['source'],audit=O['audit'],outcome=pin((A/'outcome.json').read_bytes()),action=a,successful_actions=0,later_actions='NOT_RUN',raw_object='ABSENT_AT_CAPTURE',registry='ABSENT_AT_CAPTURE',completion='ABSENT_AT_CAPTURE',empty_diagnostic_log=True,root_cause='UNESTABLISHED',source_defect_claimed=False,oom_claimed=False,controls_capsule='9bec9b79b9be260d1e9dacacf2c2bb95ab4af345',control_publication_receipt='0b2b5ab42dd1193af0508954a7e31422e376fdd6',controller_peer='96d2fd98a8153460f0c141ddcfb63dd236ec14de',source_peer='ffced1e03dbc819c71d57e56560afbf7ea20910f',native_actions_by_export=0,accepted_provider_replays=0,original8810='HOST_LOSS_UNKNOWN_UNCHANGED')
write('failure_index.json',(json.dumps(index,indent=2)+'\n').encode())
rows=[dict(relative_path=str(p.relative_to(X)),**pin(p.read_bytes())) for p in sorted(X.rglob('*')) if p.is_file() and p.name not in ('publication_queue.json','remote_map.json','publication_receipt.json')]
queue=dict(schema='p196.actual-failure-publication.v1',root=str(X),payloads=rows)
write('publication_queue.json',(json.dumps(queue,indent=2)+'\n').encode())
print(json.dumps(dict(status=index['status'],outcome=index['outcome'],failure_index=pin((X/'failure_index.json').read_bytes()),paths=len(rows),unique=len({p['git_blob'] for p in rows}),native_actions=0)))
