#!/usr/bin/env python3
"""Read-only capture of terminal originals; no native invocation."""
from pathlib import Path
import base64,hashlib,json,zlib
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-four-native-retry-v2')
X=Path('/workspace/library-files/p196-root125-next687-four-evidence-5c8c105226cc')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def save(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 return pin(b)
def jb(d):return (json.dumps(d,indent=2)+'\n').encode()
C=json.loads((W/'controls/config.json').read_bytes());R=Path(C['ram_stage']);E=W/'stage'
for t in C['targets']:
 n=t['module'];A=E/'attempts'/n.rsplit('.',1)[1]/'attempt01';O=A/'outcome.json';D=X/t['short']
 if not O.exists():print(json.dumps(dict(module=n,status='NOT_RUN_NO_ATTEMPT')));continue
 b=O.read_bytes();q=json.loads(b)
 if q['status'] not in ('SCOPED_RESEARCH_ACCEPTANCE','FAILED_PRESERVED'):
  print(json.dumps(dict(module=n,status=q['status'],actions=len(q['actions']))));continue
 if (D/'capture.json').exists():
  assert json.loads((D/'capture.json').read_bytes())['outcome']==pin(b)
  print(json.dumps(dict(module=n,status='ALREADY_CAPTURED')));continue
 assert q['module']==n and norm(q['source'])==t['source'] and norm(q['audit'])==t['audit']
 assert norm(q['control_manifest'])==pin((W/'controls/manifest.json').read_bytes())
 for a in q['actions']:
  p=Path(a['log']);assert p.parent==A and not p.is_symlink()
  assert hashlib.sha256(p.read_bytes()).hexdigest()==a['log_sha256']
  assert json.loads((A/(a['name']+'.json')).read_bytes())==a
 if q['status']=='SCOPED_RESEARCH_ACCEPTANCE':
  assert q['all_actions']==len(q['actions'])==4
  assert all(a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'] for a in q['actions'])
 files=[]
 for p in sorted(A.iterdir()):
  if p.is_file():
   assert not p.is_symlink();raw=p.read_bytes();name='attempt/'+p.name+('.txt' if p.suffix=='.lean' else '')
   save(D/name,raw);files.append(dict(relative_path=name,original_path=str(p),**pin(raw)))
 obj=R/'lib'/(n.replace('.','/')+'.olean');op=None
 if obj.exists():
  raw=obj.read_bytes();op=pin(raw)
  if 'object' in q:assert op==norm(q['object'])
  save(D/'raw'/obj.name,raw);text=base64.b64encode(zlib.compress(raw,9));parts=[]
  for i,off in enumerate(range(0,len(text),160000)):
   chunk=text[off:off+160000]+b'\n';name=f'object_parts/{i:03d}.b64.txt'
   save(D/name,chunk);parts.append(dict(relative_path=name,**pin(chunk)))
  assert zlib.decompress(base64.b64decode(b''.join((D/p['relative_path']).read_bytes().strip() for p in parts)))==raw
  desc=jb(dict(schema='p196.original-object-carrier.v1',module=n,status=q['status'],raw=op,codec='concatenate-base64-text-parts_then_base64-decode_then_zlib-decompress',parts=parts,raw_logical_git_not_claimed_physical=True))
  save(D/'object_descriptor.json',desc);files.append(dict(relative_path='object_descriptor.json',**pin(desc)));files+=parts
 if q['status']=='SCOPED_RESEARCH_ACCEPTANCE':assert op==norm(q['object'])
 assert O.read_bytes()==b
 record=dict(schema='p196.root125.terminal-capture.v1',module=n,status=q['status'],outcome=pin(b),object=op,files=files,full_theorem_assertions=t['full_theorem_assertions'],definition_signatures=t['definition_signatures'],required_actions=4,successful_actions=sum(a['status']=='passed' for a in q['actions']),capture_native_actions=0,original8810='HOST_LOSS_UNKNOWN_UNCHANGED')
 save(D/'capture.json',jb(record));print(json.dumps(dict(module=n,status=q['status'],object=op,capture=pin((D/'capture.json').read_bytes()))))
if (E/'completion.json').exists():
 q=json.loads((E/'completion.json').read_bytes());assert q['successful_proof_actions']==16
 for name in ('accepted.json','completion.json'):save(X/'batch'/name,(E/name).read_bytes())
 print(json.dumps(dict(batch='COMPLETE_ORIGINALS_CAPTURED')))
