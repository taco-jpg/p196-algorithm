from pathlib import Path
import json
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-four-future-tails30-0001/SeventeenOneU26OneFourFutureTails30.lean').read_text()
a=old.index('private theorem finite_bad');b=old.index('theorem future_four_bad_tails')
proof='''private theorem finite_lower : ∀ (q : Fin 10) (a b c : Fin 2),
    ¬good 9 2 q.val a.val b.val c.val := by
  unfold good
  decide

private theorem bad_tail_scalar (v w z a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hGood : good v w z a b c) (hCases : v=9 ∧ w=2 ∧ z<10) : False := by
  rcases hCases with ⟨rfl,rfl,hz⟩
  exact finite_lower ⟨z,hz⟩ ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ hGood

'''
s=old[:a]+proof+old[b:]
s=s.replace('SeventeenOneU26OneFourFutureTails30','SeventeenOneU26OneNineTwoFutureLower30').replace('future_four_bad_tails','future_sixteen_nine_two_lower30')
a=s.index('    ¬((q 28=11');b=s.index('  let B :=',a)
s=s[:a]+'''    q 28=9 → q 29=2 → 10≤q 30 := by
  intro h28nine h29two
  by_cases hBound : 10≤q 30
  · exact hBound
  have hCases : q 28=9 ∧ q 29=2 ∧ q 30<10 := ⟨h28nine,h29two,Nat.lt_of_not_ge hBound⟩
'''+s[b:]
s=s.replace('  exact bad_tail_scalar _ _ _ _ _ _ qa ba ca ⟨hd28,hd29,hd30⟩ hCases','  exact False.elim (bad_tail_scalar _ _ _ _ _ _ qa ba ca ⟨hd28,hd29,hd30⟩ hCases)')
module='SeventeenOneU26OneNineTwoFutureLower30';(P/(module+'.lean')).write_text(s)
a=s.index('theorem future_sixteen_nine_two_lower30');b=s.index(' := by',a);header=s[a:b]
audit='import '+module+'\nnamespace P196.Research.NineTwoLower30Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem future_sixteen_nine_two_lower30','example')+' := by\n  exact future_sixteen_nine_two_lower30 q L hq hB hL hg hcB hcC hsmall hq27 hql28 hbl28 hcl28\n#print axioms future_sixteen_nine_two_lower30\nend P196.Research.NineTwoLower30Audit\n'
(P/(module+'Audit.lean')).write_text(audit)
r=Path('/workspace/scratch/audit-seventeen-one-u26-one-four-future-tails30-0001/verify_three_stages.py').read_text().replace('SeventeenOneU26OneFourFutureTails30',module)
(P/'verify_three_stages.py').write_text(r)
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode())}))
