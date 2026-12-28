from pathlib import Path
import shutil,json
P=Path(__file__).resolve().parent;m='ComplementaryNineSevenPorts'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and r['stages'][0]['returncode']==1
h=P/'failed_attempt2';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','SOURCE_REPAIR_DELTA.json']:shutil.copy2(P/n,h/n)
s=(P/(m+'.lean')).read_text();before='    rw [hA0,hZero]\n    decide\n';after='    rw [hA0,hZero]\n';assert s.count(before)==1
t=s.replace(before,after);assert t.replace(after,before)==s;P.joinpath(m+'.lean').write_text(t)
P.joinpath('CLOSED_GOAL_CORRECTION.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'complete_inverse':True,'reason':'The explicit carry-zero rewrite already closes the numeric equality; the following decide caused no-goals error.','public_types_audit_unchanged':True},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
