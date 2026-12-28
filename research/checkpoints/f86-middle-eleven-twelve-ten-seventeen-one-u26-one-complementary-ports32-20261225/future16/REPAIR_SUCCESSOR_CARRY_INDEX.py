from pathlib import Path
import shutil,json
P=Path(__file__).resolve().parent;m='ComplementaryFutureNineSixteenBound';r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
h=P/'failed_attempt1';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','build_source.py']:shutil.copy2(P/n,h/n)
s=P.joinpath(m+'.lean').read_text();before='    simp only [Nat.add_assoc] at qhigh\n    omega\n';after='    change carry q (L-(i+1))=(16+carry q (L-(i+2)))/10 at qhigh\n    omega\n';assert s.count(before)==1
t=s.replace(before,after);assert t.replace(after,before)==s;P.joinpath(m+'.lean').write_text(t)
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'complete_inverse':True,'public_types_literal_audit_unchanged':True,'observed_failure':'Omega treated i+(1+1) and i+2 as separate carry arguments; one explicit definitionally equal change aligns the successor index with the existing bound.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
