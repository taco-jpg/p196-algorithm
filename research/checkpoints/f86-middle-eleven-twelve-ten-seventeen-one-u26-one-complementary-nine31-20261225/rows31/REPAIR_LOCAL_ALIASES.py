from pathlib import Path
import json,shutil
P=Path(__file__).resolve().parent;module='SeventeenOneU26OneComplementaryRows31'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
before=(P/(module+'.lean')).read_text();audit=(P/(module+'Audit.lean')).read_bytes()
old='''  let C := nextColumns B (L+1)
  have hC : Admissible (L+1) C := by'''
new='''  let C := nextColumns B (L+1)
  change carry B 28=0 at bl28
  change carry C 28=1 at cl28
  have hC : Admissible (L+1) C := by'''
assert before.count(old)==1
f=P/'failed_attempt1';f.mkdir()
for n in [module+'.lean',module+'Audit.lean','verify_three_stages.py','build_source.py','SOURCE_SCOPE.json']:shutil.copy2(P/n,f/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).rename(f/n)
after=before.replace(old,new);assert after.replace(new,old)==before;P.joinpath(module+'.lean').write_text(after)
assert (P/(module+'Audit.lean')).read_bytes()==audit
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'full_inverse_exact':True,'public_type_and_audit_unchanged':True,'failed_compile_seconds':r['stages'][0]['seconds'],'reason':'Change the two actual low-carry hypotheses to the local definitionally equal B/C aliases before simp matching.'},indent=2)+'\n')
