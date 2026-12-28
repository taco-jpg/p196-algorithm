from pathlib import Path
import json,hashlib,os
ROOT=Path('/workspace/scratch/p196-direct386-original8-L-native-v105')
OLD=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0003'
NEW=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0004'
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):s.update(b);g.update(b)
 return {'path':str(p),'bytes':n,'sha256':s.hexdigest(),'git_blob':g.hexdigest()}
def write(p,d):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x',encoding='utf8',newline='\n') as f:f.write(json.dumps(d,indent=2)+'\n')
assert not NEW.exists()
data=json.loads((OLD/'INPUT.json').read_text());result=json.loads((OLD/'RESULT.json').read_text())
assert result['status']=='FAILED_COMPILE' and 'olean' not in result['outputs']
before='  exact ⟨hGLow4, hGBack3, by omega, hProfiles⟩\n'
after='  refine ⟨hGLow4, hGBack3, ?_, hProfiles⟩\n  change e 4 + 10 * (carry g 5 + 1) = g 4 + 17 + carry g (L - 4)\n  omega\n'
assert data['source'].count(before)==1
source=data['source'].replace(before,after)
raw=source.encode();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='77aae620434b2f6ce455cb8848e19c73e61b5e9e'
rel=Path(*data['module'].split('.')).with_suffix('.lean')
sp=NEW/'sources'/rel;sp.parent.mkdir(parents=True);sp.write_bytes(raw)
ap=NEW/'audit/ImportedAudit.lean';ap.parent.mkdir(parents=True);ap.write_text(data['audit'])
mat=json.loads((OLD/'MATERIALIZATION.json').read_text())
for k,sub in [('dependency_source','sources'),('dependency_object','objects')]:
 old=Path(mat[k]['path']);dst=NEW/sub/old.relative_to(OLD/sub);dst.parent.mkdir(parents=True,exist_ok=True);os.link(old,dst)
 assert pin(dst)['sha256']==mat[k]['sha256'];mat[k]=pin(dst)
mat.update({'root':str(NEW),'source':pin(sp),'audit':pin(ap),'hardlink_only':True,'native_processes':0})
data.update({'root':str(NEW),'source':source,'sourcePin':pin(sp),'auditPin':pin(ap),
 'prior_native_calls':data['prior_native_calls']+result['native_processes_created'],
 'prior_native_charges':{'active_seconds':result['active_seconds'],'cleanup_seconds':result['cleanup_seconds'],'result':pin(OLD/'RESULT.json'),'retained':True},
 'source_revision':'R3 final explicit g/e change only; exact forward/inverse d6d4d6005128f8962ad1c1f5850eb49baaf72767; all public and audit bytes unchanged'})
assert data['bounds']['cumulative_active_seconds']==600.0006548740057
write(NEW/'INPUT.json',data);write(NEW/'MATERIALIZATION.json',mat)
(NEW/'RUN.py').write_text((OLD/'RUN.py').read_text())
print(json.dumps({'root':str(NEW),'input':pin(NEW/'INPUT.json'),'source':pin(sp),'audit':pin(ap),'prior_active_seconds':result['active_seconds'],'remaining_active_seconds':data['bounds']['cumulative_active_seconds']-result['active_seconds'],'native_calls':0},indent=2))
