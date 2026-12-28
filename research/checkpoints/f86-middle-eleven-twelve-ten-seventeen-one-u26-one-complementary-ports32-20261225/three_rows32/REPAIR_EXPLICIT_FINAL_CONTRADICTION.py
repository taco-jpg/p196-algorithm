from pathlib import Path
import shutil,json
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementaryThreeRows32';r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and r['stages'][0]['timed_out']
h=P/'failed_attempt1';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','build_source.py']:shutil.copy2(P/n,h/n)
s=P.joinpath(m+'.lean').read_text();before='      hcQ hcB hcC hsmall q31 q32 ql31 bz bl31\n    omega\n';after='      hcQ hcB hcC hsmall q31 q32 ql31 bz bl31\n    exact (Nat.not_le_of_lt (by decide : 11<14)) (Nat.le_trans qlower qupper)\n';assert s.count(before)==1
t=s.replace(before,after);assert t.replace(after,before)==s;P.joinpath(m+'.lean').write_text(t)
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'complete_inverse':True,'public_types_literal_audit_unchanged':True,'observed_failure':'The complete first compile hit60seconds with empty log; no declaration or tactic hotspot was observed. The final unbounded-context omega is replaced by an explicit Nat transitivity/strict-order contradiction using the two established bounds.','prior_timeout_seconds':r['stages'][0]['seconds'],'successful_stages_repeated':0},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
