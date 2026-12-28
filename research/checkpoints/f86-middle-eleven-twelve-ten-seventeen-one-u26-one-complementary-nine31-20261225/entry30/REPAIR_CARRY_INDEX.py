from pathlib import Path
import json,shutil,hashlib
P=Path(__file__).resolve().parent;module='SeventeenOneU26OneTwelveNineEntry30'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
before=(P/(module+'.lean')).read_text();audit=(P/(module+'Audit.lean')).read_bytes()
old='''  have ah28e := row_high A V 28 hA (by omega)
  have ah28 : carry A (V-28)=1 := by rw [a28] at ah28e; omega
'''
new='''  have ah28e := row_high A V 28 hA (by omega)
  change carry A (V-28)=(A 28+carry A (V-29))/10 at ah28e
  have ah28 : carry A (V-28)=1 := by rw [a28] at ah28e; omega
'''
assert before.count(old)==1
f=P/'failed_attempt1';f.mkdir()
for n in [module+'.lean',module+'Audit.lean','verify_three_stages.py','build_source.py','SOURCE_SCOPE.json']:shutil.copy2(P/n,f/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).rename(f/n)
after=before.replace(old,new);assert after.replace(new,old)==before;P.joinpath(module+'.lean').write_text(after)
assert (P/(module+'Audit.lean')).read_bytes()==audit
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'full_inverse_exact':True,'public_type_and_audit_unchanged':True,'reason':'Normalize the definitionally equal28+1 carry index to29 before arithmetic; retain all assumptions and conclusion.','failed_compile_seconds':r['stages'][0]['seconds']},indent=2)+'\n')
print(json.dumps({'source_bytes':len(after.encode()),'source_sha256':hashlib.sha256(after.encode()).hexdigest()}))
