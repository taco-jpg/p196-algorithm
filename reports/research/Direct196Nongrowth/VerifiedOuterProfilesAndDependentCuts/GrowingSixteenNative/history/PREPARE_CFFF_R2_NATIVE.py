from pathlib import Path
import json,hashlib,os
ROOT=Path('/workspace/scratch/p196-direct386-original8-L-native-v105')
OLD=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0002'
NEW=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0003'
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):s.update(b);g.update(b)
 return {'path':str(p),'bytes':n,'sha256':s.hexdigest(),'git_blob':g.hexdigest()}
def write(p,d):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x',encoding='utf8',newline='\n') as f:f.write(json.dumps(d,indent=2)+'\n')
assert not NEW.exists()
oldinput=json.loads((OLD/'INPUT.json').read_text());result=json.loads((OLD/'RESULT.json').read_text())
assert result['status']=='FAILED_COMPILE' and not result['outputs']
source=(ROOT/'CFFF_R2_PENDING.lean').read_text()
assert pin(ROOT/'CFFF_R2_PENDING.lean')['git_blob']=='a4fed0c775a3c4fab4212a83d6e5ae2f086da2c4'
rel=Path(*oldinput['module'].split('.')).with_suffix('.lean')
sp=NEW/'sources'/rel;sp.parent.mkdir(parents=True);sp.write_text(source)
ap=NEW/'audit/ImportedAudit.lean';ap.parent.mkdir(parents=True);ap.write_text(oldinput['audit'])
mat=json.loads((OLD/'MATERIALIZATION.json').read_text())
for k,sub in [('dependency_source','sources'),('dependency_object','objects')]:
 old=Path(mat[k]['path']);dst=NEW/sub/old.relative_to(OLD/sub);dst.parent.mkdir(parents=True,exist_ok=True);os.link(old,dst)
 assert pin(dst)['sha256']==mat[k]['sha256'];mat[k]=pin(dst)
mat.update({'root':str(NEW),'source':pin(sp),'audit':pin(ap),'hardlink_only':True,'native_processes':0})
data=dict(oldinput)
data.update({'root':str(NEW),'source':source,'sourcePin':pin(sp),'auditPin':pin(ap),
 'prior_native_calls':oldinput['prior_native_calls']+result['native_processes_created'],
 'prior_native_charges':{'active_seconds':result['active_seconds'],'cleanup_seconds':result['cleanup_seconds'],'result':pin(OLD/'RESULT.json'),'earlier_result':'f4c2a29463998b13f73076bf8214a6d92c39cb49','retained':True},
 'source_revision':'Exact authorized R2 a4fed0c7; all public and audit bytes unchanged',
 'bounds':{'cumulative_active_seconds':result['active_seconds']+300,'replay_seconds':120,'cleanup_seconds':5},
 'additional_allowance':{'active_seconds':300,'replay_cap_seconds':120,'authority':'Root explicit message authorizing R2 a4fed0c7 additional300s/replay120; same lane and prior charges retained','prior_active_seconds':result['active_seconds'],'prior_cleanup_seconds':result['cleanup_seconds']},
 'claim':{**oldinput['claim'],'expires':1798497775147}})
write(NEW/'INPUT.json',data);write(NEW/'MATERIALIZATION.json',mat)
(NEW/'RUN.py').write_text((OLD/'RUN.py').read_text())
print(json.dumps({'root':str(NEW),'input':pin(NEW/'INPUT.json'),'source':pin(sp),'audit':pin(ap),'cumulative_cap':data['bounds']['cumulative_active_seconds'],'prior':result['active_seconds'],'native_calls':0},indent=2))
