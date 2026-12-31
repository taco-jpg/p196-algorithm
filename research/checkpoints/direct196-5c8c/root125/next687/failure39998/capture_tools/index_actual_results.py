#!/usr/bin/env python3
"""Index an observed terminal invocation and exact captured originals; no proof execution."""
from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root124-next687-four-native-v1')
X=Path('/workspace/library-files/p196-root124-next687-four-evidence-5c8c105226cc')
def pin(b):
 if isinstance(b,Path):b=b.read_bytes()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(p,x):
 b=(json.dumps(x,indent=2)+'\n').encode();p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 return pin(b)
C=json.loads((W/'controls/config.json').read_bytes())
inv=json.loads((P/'original_native_invocation.json').read_bytes());term=json.loads((P/'original_native_terminal.json').read_bytes())
assert term['session_id']==inv['session_id'] and term['exit_code'] in (0,1)
rows=[];accepted=[]
for t in C['targets']:
 n=t['module'];A=W/'stage/attempts'/n.rsplit('.',1)[1]/'attempt01';D=X/t['short']
 if not (A/'outcome.json').exists():
  assert not A.exists();rows.append(dict(module=n,short=t['short'],status='NOT_RUN_NO_ATTEMPT',source=t['source'],audit=t['audit'],outcome=None,accepted=False));continue
 out=json.loads((A/'outcome.json').read_bytes());cap=json.loads((D/'capture.json').read_bytes())
 assert cap['outcome']==pin(A/'outcome.json') and cap['status']==out['status'] and out['status'] in ('SCOPED_RESEARCH_ACCEPTANCE','FAILED_PRESERVED')
 row=dict(module=n,short=t['short'],status=out['status'],source=t['source'],audit=t['audit'],outcome=pin(A/'outcome.json'),object=cap['object'],capture=pin(D/'capture.json'),accepted=out['status']=='SCOPED_RESEARCH_ACCEPTANCE',full_theorem_assertions=t['full_theorem_assertions'],definition_signatures=t['definition_signatures'],definition_body_assertions=t['definition_body_assertions'],seconds=[a['seconds'] for a in out['actions']])
 if (D/'object_descriptor.json').exists():row['object_descriptor']=pin(D/'object_descriptor.json')
 if row['accepted']:
  assert len(out['actions'])==out['all_actions']==4 and all(a['status']=='passed' for a in out['actions']);row['axioms']=out['axioms'];accepted.append(n)
 rows.append(row)
assert accepted==C['fixed_order'][:len(accepted)]
reg=None;completion=None
if (W/'stage/accepted.json').exists():
 r=json.loads((W/'stage/accepted.json').read_bytes());assert set(r)==set(accepted);b=(W/'stage/accepted.json').read_bytes();p=X/'batch/accepted.json';p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 reg=pin(b)
else:assert accepted==[]
if (W/'stage/completion.json').exists():
 assert len(accepted)==4 and term['exit_code']==0;completion=pin(W/'stage/completion.json')
else:assert term['exit_code']!=0
index=dict(schema='p196.next687.original-native-result-index.v1',status='SCOPED_RESEARCH_ACCEPTANCE' if len(accepted)==4 else 'PARTIAL_NATIVE_RESULT_PRESERVED',original_session=inv['session_id'],original_collected_exit_code=term['exit_code'],invocations=1,owner='/root/lean_environment',targets=rows,accepted_targets=accepted,full_theorem_assertions=len(accepted),definition_signatures=len(accepted),definition_body_assertions=len(accepted),successful_required_actions=4*len(accepted),accepted_registry=reg,completion=completion,config=pin(W/'controls/config.json'),manifest=pin(W/'controls/manifest.json'),controls_map='0ca03394e74af9bc797a0beb66276df2dc950661',accepted_provider_compilations=0,accepted_provider_replays=0,terminal_exclusion_claimed=False,original8810='HOST_LOSS_UNKNOWN_UNCHANGED')
ip=save(X/'acceptance_index.json',index)
files=[]
for p in sorted(X.rglob('*')):
 if p.is_file() and 'raw' not in p.relative_to(X).parts and p.name not in ('publication_queue.json','remote_map.json','publication_receipt.json'):
  b=p.read_bytes();b.decode();files.append(dict(relative_path=str(p.relative_to(X)),source_path=str(p),**pin(b)))
save(X/'publication_queue.json',dict(schema='p196.next687.actual-evidence-publication-queue.v1',files=files,original_session=inv['session_id'],collected_exit_code=term['exit_code'],capture_native_actions=0))
print(json.dumps(dict(index=ip,accepted=len(accepted),required_successes=4*len(accepted),paths=len(files),unique=len({p['git_blob'] for p in files}))))
