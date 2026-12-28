from pathlib import Path
import json
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001/SeventeenOneU26OneNineTwoFutureLower30.lean').read_text()
module='SeventeenOneU26OneThirteenSixteenFutureLower30'
s=old.replace('SeventeenOneU26OneNineTwoFutureLower30',module).replace('future_sixteen_nine_two_lower30','future_sixteen_thirteen_sixteen_lower30')
ops=[('∀ (q : Fin 10) (a b c : Fin 2),','∀ (q : Fin 2) (a b c : Fin 2),'),('¬good 9 2 q.val','¬good 13 16 q.val'),('(hCases : v=9 ∧ w=2 ∧ z<10)','(hCases : v=13 ∧ w=16 ∧ z<2)'),('q 28=9 → q 29=2 → 10≤q 30','q 28=13 → q 29=16 → 2≤q 30'),('by_cases hBound : 10≤q 30','by_cases hBound : 2≤q 30'),('have hCases : q 28=9 ∧ q 29=2 ∧ q 30<10','have hCases : q 28=13 ∧ q 29=16 ∧ q 30<2')]
for a,b in ops:assert s.count(a)==1;s=s.replace(a,b)
P.joinpath(module+'.lean').write_text(s)
a=s.index('theorem future_sixteen_thirteen_sixteen_lower30');b=s.index(' := by',a);header=s[a:b]
audit='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem future_sixteen_thirteen_sixteen_lower30','example')+' := by\n  exact future_sixteen_thirteen_sixteen_lower30 q L hq hB hL hg hcB hcC hsmall hq27 hql28 hbl28 hcl28\n#print axioms future_sixteen_thirteen_sixteen_lower30\n'
P.joinpath(module+'Audit.lean').write_text(audit)
runner=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001/verify_three_stages.py').read_text().replace('SeventeenOneU26OneNineTwoFutureLower30',module)
P.joinpath('verify_three_stages.py').write_text(runner)
P.joinpath('SOURCE_TRANSFER.json').write_text(json.dumps({'source_supplier':'cf9feb25ae09afc5b7e36a1076463d1b15b29668','private_arithmetic_and_actual_future_body_unchanged':True,'specific_new_guard':['q28=13','q29=16'],'new_consequence':'2<=q30','bounded_scalar_cases':16,'literal_substitutions':ops},indent=2)+'\n')
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode())}))
