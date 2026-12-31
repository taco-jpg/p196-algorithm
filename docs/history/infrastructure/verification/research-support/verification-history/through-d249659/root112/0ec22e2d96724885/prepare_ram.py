#!/usr/bin/env python3
"""Copy exact accepted pairs to a fresh owned tmpfs context; no proof execution."""
from pathlib import Path
import hashlib,json,os,shutil
W=Path(__file__).resolve().parent;C=json.loads((W/'controls/config.json').read_bytes());P=json.loads((W/'input/providers.json').read_bytes());R=Path(C['ram_stage']);H=Path(C['provider_authority']['inherited125_root']);HC=json.loads((H/'controls/config.json').read_bytes());HR=Path(HC['ram_stage'])
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def rel(n,kind):return ('sources/' if kind=='source' else 'lib/')+n.replace('.','/')+('.lean' if kind=='source' else '.olean')
assert os.sched_getaffinity(0)=={6},'pure preparation on CPU6 only'
assert not R.exists() and not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
expected=sum(p[k]['bytes'] for p in P['providers'].values() for k in ('source','object'))+sum(t['source']['bytes']+t['audit']['bytes'] for t in C['targets'])
assert shutil.disk_usage('/dev/shm').free>expected+64*1024*1024
R.mkdir(mode=0o700);rows=[]
for n in P['topological_order']:
 p=P['providers'][n]
 for kind in ('source','object'):
  candidates=[HR/rel(n,kind)]
  if p.get('persistent_object_path') and kind=='object':candidates.append(Path(p['persistent_object_path']))
  if p[kind].get('path'):candidates.append(Path(p[kind]['path']))
  found=None
  for q in candidates:
   if q.is_file() and not q.is_symlink():
    b=q.read_bytes()
    if pin(b)==normal(p[kind]):found=q;break
  assert found is not None,('Exact accepted input unavailable',n,kind,[str(x) for x in candidates])
  d=R/rel(n,kind);d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b);assert pin(d.read_bytes())==normal(p[kind])
  rows.append(dict(module=n,kind=kind,relative_path=rel(n,kind),custody_read=str(found),original_authority=p[kind],**pin(b)))
for t in C['targets']:
 for kind,path in [('source',t['source_path']),('audit',t['audit_path'])]:
  b=(W/path).read_bytes();assert pin(b)==normal(t[kind]);d=R/path;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b);assert pin(d.read_bytes())==normal(t[kind]);rows.append(dict(module=t['module'],kind=kind,relative_path=path,custody_read=str(W/path),**pin(b)))
assert len(list((R/'lib').rglob('*.olean')))==127 and len(list((R/'sources').rglob('*.lean')))==133
result=dict(schema='p196.six-continuations.exact-ram-restoration.v1',status='EXACT127_PAIRS_PLUS_SIX_UNCOMPILED_SOURCES',ram_root=str(R),actual_tmpfs=True,existing_provider_count=127,new_target_count=6,source_count=133,object_count=127,new_target_objects=0,rows=rows,bytes_written=sum(x['bytes'] for x in rows),native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0)
(W/'stage').mkdir(exist_ok=True);(W/'stage/restoration.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ('status','existing_provider_count','new_target_count','source_count','object_count','bytes_written','native_actions')}))
