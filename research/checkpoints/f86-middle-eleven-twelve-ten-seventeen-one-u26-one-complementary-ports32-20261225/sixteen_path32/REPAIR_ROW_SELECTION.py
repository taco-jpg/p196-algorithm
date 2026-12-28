from pathlib import Path
import shutil,json
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementarySixteen32';r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
h=P/'failed_attempt1';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','build_source.py']:shutil.copy2(P/n,h/n)
s=P.joinpath(m+'.lean').read_text();before='  simp [ComplementaryRows17,Prod.mk.injEq] at h\n  simp [SixteenRows4,Prod.mk.injEq]\n  omega\n';after='  simp [ComplementaryRows17,Prod.mk.injEq] at h\n  rcases h with '+ ' | '.join('h' for _ in range(17))+'\n  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩\n  all_goals simp_all [SixteenRows4,Prod.mk.injEq]\n'
assert s.count(before)==1;t=s.replace(before,after);assert t.replace(after,before)==s;P.joinpath(m+'.lean').write_text(t)
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'complete_inverse':True,'public_types_literal_audit_unchanged':True,'observed_failure':'The final omega invocation had no usable constraints after the tuple disjunction. The exact17 disjuncts are now destructured, substituted and simplified against the explicit conditional ports.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
