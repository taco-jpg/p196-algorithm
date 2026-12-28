from pathlib import Path
import json,shutil,hashlib
P=Path(__file__).resolve().parent
module='ComplementaryNineSevenStep'
report=json.loads((P/'LEAN_VERIFICATION.json').read_text())
assert report['status']=='FAILED' and len(report['stages'])==1 and report['stages'][0]['returncode']==1
assert not (P/(module+'.olean')).exists()
before=(P/(module+'.lean')).read_text();audit=(P/(module+'Audit.lean')).read_bytes()
old='''    (he : x=(p+b)/10) (hu : p%10+x=2) : p=2 ∨ p=11 := by
  omega
'''
new='''    (he : x=(p+b)/10) (hu : p%10+x=2) : p=2 ∨ p=11 := by
  by_cases hSmall : p<10
  · rw [Nat.mod_eq_of_lt hSmall] at hu
    have hx0 : x=0 := by rw [he]; exact Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hx1 : x=1 := by omega
    have hpDiv : p/10=1 := by omega
    have hm := Nat.mod_add_div p 10
    exact Or.inr (by omega)
'''
assert before.count(old)==1
failed=P/'failed_attempt1';failed.mkdir()
for n in [module+'.lean',module+'Audit.lean','verify_three_stages.py','build_source.py','SOURCE_SCOPE.json']:
 shutil.copy2(P/n,failed/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).rename(failed/n)
after=before.replace(old,new);assert after.replace(new,old)==before
P.joinpath(module+'.lean').write_text(after)
assert (P/(module+'Audit.lean')).read_bytes()==audit
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'forward_and_inverse_exact':True,'public_type_and_literal_audit_unchanged':True,'reason':'Normalize the private growing-port remainder by splitting p<10 versus10<=p before the arithmetic conclusion. The previous omega call did not resolve the paired quotients.','failed_compile_seconds':report['stages'][0]['seconds']},indent=2)+'\n')
print(json.dumps({'source_bytes':len(after.encode()),'source_sha256':hashlib.sha256(after.encode()).hexdigest(),'audit_unchanged':True}))
