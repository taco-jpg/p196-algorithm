#!/usr/bin/env python3
"""Stage exact accepted inputs only; execute no Lean or checker action."""
from pathlib import Path
import hashlib,json,os,shutil
W=Path(__file__).resolve().parent
C=json.loads((W/'controls/config.json').read_bytes())
P=json.loads((W/'input/providers.json').read_bytes())
R=Path(C['ram_stage'])
H=Path(C['local_recovery']['custody_root'])/'providers'
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def rel(n,kind):return ('sources/' if kind=='source' else 'lib/')+n.replace('.','/')+('.lean' if kind=='source' else '.olean')
cpu=json.loads((W/'input/hosted_cpu.json').read_bytes())
assert C['preparation_cpu']=='ACTUAL_HOSTED_SELECTED_CPU_RECORDED_BEFORE_PREPARATION'
assert os.sched_getaffinity(0)=={cpu['selected_cpu']} and cpu['cpu_count']==1
assert cpu['location_delta_only'] is True and cpu['gate_limits_unchanged'] is True
assert not R.exists() and not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
expected=sum(p[k]['bytes'] for p in P['providers'].values() for k in ('source','object'))+sum(t['source']['bytes']+t['audit']['bytes'] for t in C['targets'])
assert shutil.disk_usage('/dev/shm').free>expected+64*1024*1024
assert any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines())
R.mkdir(mode=0o700);rows=[]
for n in P['topological_order']:
 for kind in ('source','object'):
  p=P['providers'][n][kind];q=H/rel(n,kind)
  assert q.is_file() and not q.is_symlink(),('Missing exact custody input',n,kind)
  b=q.read_bytes();assert pin(b)==normal(p)
  d=R/rel(n,kind);d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b);assert pin(d.read_bytes())==normal(p)
  rows.append(dict(module=n,kind=kind,relative_path=rel(n,kind),custody_read=str(q),original_authority=p,**pin(b)))
for t in C['targets']:
 for kind,path in [('source',t['source_path']),('audit',t['audit_path'])]:
  b=(W/path).read_bytes();assert pin(b)==normal(t[kind]);d=R/path;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b);assert pin(d.read_bytes())==normal(t[kind])
  rows.append(dict(module=t['module'],kind=kind,relative_path=path,custody_read=str(W/path),**pin(b)))
assert len(list((R/'lib').rglob('*.olean')))==124 and len(list((R/'sources').rglob('*.lean')))==126
result=dict(schema='p196.two-independent.exact-ram-restoration.v1',status='EXACT124_PAIRS_PLUS_TWO_UNCOMPILED_SOURCES',ram_root=str(R),actual_tmpfs=True,existing_provider_count=124,new_target_count=2,source_count=126,object_count=124,new_target_objects=0,rows=rows,bytes_written=sum(x['bytes'] for x in rows),native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0)
(W/'stage').mkdir(exist_ok=True);(W/'stage/restoration.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ('status','existing_provider_count','new_target_count','source_count','object_count','bytes_written','native_actions')}))
