import hashlib,json,os,shutil
from pathlib import Path
R=Path(__file__).resolve().parent;B=Path('/workspace/scratch/p196-root370-L448918-native-v111')
def read(p):return json.loads(Path(p).read_text())
def pin(p):
 b=Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,d):
 with Path(p).open('x')as f:f.write(json.dumps(d,indent=2)+'\n')
f=read(R/'FROZEN_CONSTRUCTION_INPUT.json');d=read(B/'INPUT.json');old=read(B/'PLAN.json');assert not(R/'PLAN.json').exists()
module=f['module'];rel=Path(*module.split('.'));s=R/'sources'/rel.with_suffix('.lean');a=R/'audit/ImportedAudit.lean'
s.parent.mkdir(parents=True,exist_ok=True);a.parent.mkdir(parents=True,exist_ok=True);s.write_text(f['source']);a.write_text(f['audit'])
assert pin(s)['git_blob']==f['source_git_blob'] and pin(a)['git_blob']==f['audit_git_blob']
closure=[]
for row in old['accepted_closure']:
 out={'module':row['module']};r=Path(*row['module'].split('.'))
 for key,kind,ext in [('source','sources','.lean'),('object','objects','.olean')]:
  origin=Path(row[key]['path']);assert pin(origin)['sha256']==row[key]['sha256'];dest=R/kind/r.with_suffix(ext);dest.parent.mkdir(parents=True,exist_ok=True);os.link(origin,dest);out[key]=pin(dest)
 closure.append(out)
dp=next(x for x in closure if x['module']==d['dependency']['module'])
shutil.copyfile('/workspace/scratch/p196-root370-runner-v111/RUN.py',R/'RUN.py');assert pin(R/'RUN.py')['git_blob']=='921014bc8f07d50139131c2eaa4059178fbb4679'
d.update({'root':str(R),'module':module,'source':f['source'],'audit':f['audit'],'sourcePin':pin(s),'auditPin':pin(a),'claim':f['claim'],'closure':{'nodes':len(closure),'rows':closure},'endpoints':f['endpoints'],'prior_native_calls':1,'bounds':{'cumulative_active_seconds':189.13085922200116,'replay_seconds':120},'peer':f['peer'],'qualification':'Second M2244-high native after four private affine-context repairs; public types and audit unchanged. Original110.86914077799884s retained, remaining189.13085922200116s under original300s cap. No provider replay.'})
d['dependency'].update({'source':dp['source']['path'],'object':dp['object']['path']})
put(R/'INPUT.json',d);put(R/'MATERIALIZATION.json',{'root':str(R),'closure':closure,'source':pin(s),'audit':pin(a),'dependency_source':dp['source'],'dependency_object':dp['object'],'runner':pin(R/'RUN.py')})
print(json.dumps({'source':pin(s),'audit':pin(a),'input':pin(R/'INPUT.json'),'native':0},indent=2))
