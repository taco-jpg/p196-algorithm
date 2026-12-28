from pathlib import Path
import json,shutil
P=Path(__file__).resolve().parent;module='ComplementaryFutureNineStep'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1 and not r['stages'][0]['timed_out']
before=(P/(module+'.lean')).read_text();old='      refine ⟨by intro h; cases h,?_⟩';new='      refine ⟨(by intro h; cases h),?_⟩';assert before.count(old)==1
f=P/'failed_attempt2';f.mkdir()
for n in [module+'.lean',module+'Audit.lean','verify_three_stages.py','SOURCE_REPAIR_DELTA.json']:shutil.copy2(P/n,f/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).rename(f/n)
after=before.replace(old,new);assert after.replace(new,old)==before;P.joinpath(module+'.lean').write_text(after)
P.joinpath('CONSTRUCTOR_SCOPE_CORRECTION.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'full_inverse_exact':True,'source_type_and_audit_unchanged':True,'failed_compile_seconds':r['stages'][0]['seconds'],'reason':'Parenthesize the contradiction subproof so the comma separates both conjunction fields.'},indent=2)+'\n')
