from pathlib import Path
import json, hashlib, os
ROOT=Path('/workspace/scratch/p196-direct386-original8-L-native-v105')
OLD=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0001'
NEW=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0002'
def pin(p):
 p=Path(p); size=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(size).encode()+b'\0');n=0
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):s.update(b);g.update(b);n+=len(b)
 assert n==size
 return {'path':str(p),'bytes':n,'sha256':s.hexdigest(),'git_blob':g.hexdigest()}
def write(p,d):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x',encoding='utf8',newline='\n') as f:f.write(json.dumps(d,indent=2)+'\n')
assert not NEW.exists()
oldinput=json.loads((OLD/'INPUT.json').read_text())
previous=json.loads((OLD/'RESULT.json').read_text())
assert previous['status']=='FAILED_COMPILE' and not previous['outputs']
oldsource=oldinput['source']
before='  have hXCases : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9 := by omega\n'
after='''  have hXCases : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9 := by
    clear hRG hGBack hGE hHigh hd
    have hx9 : x ≤ 9 := by omega
    have hv9 : 9 ≤ v := by omega
    by_cases hx8 : x ≤ 8
    · have hUVExact : v = 2 * x + 1 + a := by omega
      have hv18 : v ≤ 18 := by omega
      by_cases hv10 : 10 ≤ v
      · have hVRExact : r + 20 = 2 * v + b := by omega
        omega
      · omega
    · omega
'''
assert oldsource.count(before)==1
source=oldsource.replace(before,after)
assert source.replace(after,before)==oldsource
rel=Path(*oldinput['module'].split('.')).with_suffix('.lean')
sp=NEW/'sources'/rel;sp.parent.mkdir(parents=True);sp.write_text(source)
ap=NEW/'audit/ImportedAudit.lean';ap.parent.mkdir(parents=True);ap.write_text(oldinput['audit'])
mat=json.loads((OLD/'MATERIALIZATION.json').read_text())
for k,sub in [('dependency_source','sources'),('dependency_object','objects')]:
 old=Path(mat[k]['path']);dst=NEW/sub/old.relative_to(OLD/sub)
 dst.parent.mkdir(parents=True,exist_ok=True);os.link(old,dst)
 assert pin(dst)['sha256']==mat[k]['sha256']
 mat[k]=pin(dst)
mat.update({'root':str(NEW),'source':pin(sp),'audit':pin(ap),'hardlink_only':True,'native_processes':0})
input_data=dict(oldinput)
input_data.update({'root':str(NEW),'source':source,'sourcePin':pin(sp),'auditPin':pin(ap),
 'prior_native_calls':previous['native_processes_created'],
 'prior_native_charges':{'active_seconds':previous['active_seconds'],'cleanup_seconds':previous['cleanup_seconds'],'result':pin(OLD/'RESULT.json'),'failure':'SIGKILL (-9), timer not fired, cause unknown; no outputs'},
 'source_revision':'hXCases-only bounded proof partition; same public type, same audit, all other source bytes literal'})
write(NEW/'INPUT.json',input_data);write(NEW/'MATERIALIZATION.json',mat)
(NEW/'RUN.py').write_text((OLD/'RUN.py').read_text())
delta={'schema':'386-cfff-private-hXCases-proof-repair-v1','original':pin(OLD/'sources'/rel),'selected':pin(sp),'audit_original':pin(OLD/'audit/ImportedAudit.lean'),'audit_selected':pin(ap),'before':before,'after':after,'inverse_literal_equal':True,'public_and_all_other_bytes_unchanged':True,'cause_of_old_SIGKILL':'unknown','old_stage_not_rerun':True,'prior_charge':previous['active_seconds'],'remaining_active':300-previous['active_seconds'],'new_native_calls':0}
write(NEW/'EXACT_DELTA.json',delta)
print(json.dumps({'source':pin(sp),'audit':pin(ap),'delta':pin(NEW/'EXACT_DELTA.json'),'remaining':300-previous['active_seconds'],'native_calls':0},indent=2))
