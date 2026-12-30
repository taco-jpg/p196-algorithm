#!/usr/bin/env python3
"""Restore the reviewed NOT_RUN RAM stage from exact accepted bytes; no proof actions."""
from pathlib import Path
import hashlib,json,os,shutil
D=Path(__file__).resolve().parent
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def exact(b,p):assert pin(b)==norm(p)
Craw=(D/'input/selected_config.json').read_bytes()
exact(Craw,dict(bytes=99703,sha256='ac4da8edb8190c25fd742ce6d15cf56d7e2c0e228e59c1c26e89f85f5fa3b92c',git_blob='2a19cd872bed7effc210d532f8cfe37d2441b815'))
C=json.loads(Craw);Praw=(D/'input/selected132.json').read_bytes();P=json.loads(Praw)
A=json.loads((D/'restored132_result.json').read_bytes())
assert A['status']=='RESTORED_EXACT132_NO_PROOF_EXECUTION' and A['provider_table']==pin(Praw)
R=Path(C['ram_stage']);W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3')
assert R==Path('/dev/shm/p196-root125-next687-remaining-three-5c8c105226cc-v3')
assert os.sched_getaffinity(0)=={6} and not R.exists()
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
assert any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines())
needed=sum(row[k]['bytes'] for row in P['providers'].values() for k in ('source','object'))+sum(t[k]['bytes'] for t in C['targets'] for k in ('source','audit'))
assert shutil.disk_usage('/dev/shm').free>needed+64*1024*1024
R.mkdir(mode=0o700);rows=[]
def copy(src,rel,wanted,kind,module):
 assert src.is_file() and not src.is_symlink()
 b=src.read_bytes();exact(b,wanted)
 dst=R/rel;assert not dst.exists() and all(not x.is_symlink() for x in dst.parents)
 dst.parent.mkdir(parents=True,exist_ok=True)
 with dst.open('xb') as f:f.write(b)
 exact(dst.read_bytes(),wanted)
 rows.append(dict(module=module,kind=kind,relative_path=rel,current_custody=str(src),**pin(b)))
for n in P['topological_order']:
 for kind in ('source','object'):
  rel=('sources/' if kind=='source' else 'lib/')+n.replace('.','/')+('.lean' if kind=='source' else '.olean')
  copy(D/'providers'/rel,rel,P['providers'][n][kind],kind,n)
for t in C['targets']:
 for kind in ('source','audit'):copy(D/'target_inputs'/t[kind]['git_blob'],t[kind+'_path'],t[kind],kind,t['module'])
assert len(list((R/'sources').rglob('*.lean')))==135 and len(list((R/'lib').rglob('*.olean')))==132
assert sum(x['bytes'] for x in rows)==needed==104528114
report=dict(schema='p196.root126.actual-frozen-v3-ram-restoration.v1',status='EXACT132_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES',config=pin(Craw),provider_table=pin(Praw),frozen_manifest=dict(bytes=57710,sha256='01da3b1b83fbf250cac2affc9b62b337a840469a46cf7d1b46bc028f76ddd07c',git_blob='391ca76c96bc087e24ea4255797714056156f903'),ram_root=str(R),actual_tmpfs=True,rows=rows,bytes_written=needed,existing_provider_count=132,new_target_count=3,source_count=135,object_count=132,new_target_objects=0,original_frozen_receipt_preserved=True,external_receipt_does_not_modify_frozen_controls=True,old8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED',v3='NOT_RUN',native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0)
out=D/'ram_restoration_result.json'
assert not out.exists()
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ('status','source_count','object_count','bytes_written','native_actions')}))

