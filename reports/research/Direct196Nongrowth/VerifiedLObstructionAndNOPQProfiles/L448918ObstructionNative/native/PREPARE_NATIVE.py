import copy,hashlib,json,os,shutil
from pathlib import Path
R=Path(__file__).resolve().parent
B=Path('/workspace/scratch/p196-root370-L448918-native-v111')
def read(p):return json.loads(Path(p).read_text())
def pin(p):
 b=Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,d):
 with Path(p).open('x') as f:f.write(json.dumps(d,indent=2)+'\n')
f=read(R/'FROZEN_CONSTRUCTION_INPUT.json');d=read(B/'INPUT.json');old=read(B/'PLAN.json')
assert not (R/'PLAN.json').exists() and not (R/'RESULT.json').exists()
module=f['module'];rel=Path(*module.split('.'));s=R/'sources'/rel.with_suffix('.lean');a=R/'audit/ImportedAudit.lean'
s.parent.mkdir(parents=True,exist_ok=True);a.parent.mkdir(parents=True,exist_ok=True)
s.write_text(f['source']);a.write_text(f['audit'])
assert pin(s)['git_blob']==f['source_git_blob'] and pin(a)['git_blob']==f['audit_git_blob']
depmod=old['module'];dep={'module':depmod,'source':old['selected']['source'],'object':pin(B/'objects'/Path(*depmod.split('.')).with_suffix('.olean'))}
assert dep['object']['sha256']=='55fbf9f962c5cb461fe95531c2d1f4906c902e6d4f27ed3d325427ab6780f6c7'
G=Path('/workspace/scratch/p196-root370-L9L14-growing-native-v112')
gr=read(G/'RESULT.json');assert gr['status']=='THREEPASS_EXACT_SELECTED_TARGET'
growdep={'module':gr['module'],'source':gr['selected']['source'],'object':gr['outputs']['olean']}
assert growdep['object']['sha256']=='ea3285b84790f90d4fb289d1a5f038dfe595fa289fc6c5624a30d0dcf03c4608'
closure=[]
for row in old['accepted_closure']+[dep,growdep]:
 out={'module':row['module']};r=Path(*row['module'].split('.'))
 for key,kind,suffix in [('source','sources','.lean'),('object','objects','.olean')]:
  origin=Path(row[key]['path']);dest=R/kind/r.with_suffix(suffix);dest.parent.mkdir(parents=True,exist_ok=True)
  assert pin(origin)['sha256']==row[key]['sha256'];os.link(origin,dest);out[key]=pin(dest)
 closure.append(out)
dp=closure[-1]
shutil.copyfile('/workspace/scratch/p196-root370-runner-v111/RUN.py',R/'RUN.py')
assert pin(R/'RUN.py')['git_blob']=='921014bc8f07d50139131c2eaa4059178fbb4679'
d.update({'root':str(R),'module':module,'source':f['source'],'audit':f['audit'],'sourcePin':pin(s),'auditPin':pin(a),'claim':f['claim'],'closure':{'nodes':len(closure),'rows':closure},'endpoints':f['endpoints'],'prior_native_calls':0,'bounds':{'cumulative_active_seconds':300,'replay_seconds':120},'peer':f['peer'],'qualification':'First exact phase-free L448918 raw5/full12 native. Reuses accepted L448918 and growing-L9/L14 objects plus Prefix/Foundation; no source/audit edits or provider replay.'})
d['dependency']={'module':depmod,'source':dp['source']['path'],'object':dp['object']['path'],'sourceSHA256':dp['source']['sha256'],'objectSHA256':dp['object']['sha256'],'acceptedKey':'direct-threepass:23fb681d91860b6b09c7624a6eda17e7e866f6c4'}
put(R/'INPUT.json',d)
put(R/'MATERIALIZATION.json',{'root':str(R),'closure':closure,'source':pin(s),'audit':pin(a),'dependency_source':dp['source'],'dependency_object':dp['object'],'runner':pin(R/'RUN.py')})
print(json.dumps({'status':'MATERIALIZED_EXACT','source':pin(s),'audit':pin(a),'input':pin(R/'INPUT.json'),'closure_modules':[x['module']for x in closure],'native_invocations':0},indent=2))
