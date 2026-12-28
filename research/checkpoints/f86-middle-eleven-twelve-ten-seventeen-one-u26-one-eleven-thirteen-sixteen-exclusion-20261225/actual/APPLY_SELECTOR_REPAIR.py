from pathlib import Path
import json,shutil,hashlib
P=Path(__file__).resolve().parent;module='SeventeenOneU26OneElevenThirteenElevenExclusion'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1 and r['stages'][0]['returncode']==1
F=P/'failed_attempt1';F.mkdir()
for n in [module+'.lean',module+'Audit.lean','build_source.py','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:
 shutil.copy2(P/n,F/n)
s=(P/(module+'.lean')).read_text();a='  simp [AllowedPairs52] at h\n  omega';b='  simp [AllowedPairs52,Prod.mk.injEq] at h\n  omega';assert s.count(a)==1
t=s.replace(a,b);assert t.replace(b,a)==s
P.joinpath(module+'.lean').write_text(t)
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'status':'EXACT_PRIVATE_SELECTOR_NORMALIZATION','before':a,'after':b,'whole_inverse_exact':True,'public_type_unchanged':True,'audit_unchanged':True,'failed_compile_seconds':r['stages'][0]['seconds'],'finding':'The first private selector left product equalities opaque to omega; explicitly simplify Prod.mk.injEq before arithmetic projection. No mathematical statement is changed.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
assert not (P/(module+'.olean')).exists()
