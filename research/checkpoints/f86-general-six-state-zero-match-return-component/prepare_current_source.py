from pathlib import Path
import json
r=Path(__file__).resolve().parent
s=(r/'failed_attempt1/SCALARS.lean.txt').read_text().replace('(hk : k ≤ 1)', '(_hk : k ≤ 1)')
s=s.replace('u = 18 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1 := by','(u = 17 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨\n    (u = 18 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) := by')
s+='''
private theorem seventeen_next_scalar (u t r q a b c : Nat)
    (hLower : 7 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
  have uc : u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

private theorem base_seven_predecessor_lower (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 7 a low alpha beta delta p) : 6 ≤ p := by
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

private theorem seven_incoming_nine_digit (p k n : Nat)
    (hp : p ≤ 18) (hLower : 6 ≤ p) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : 9 = p % 10 + 7 + k) :
    p = 11 ∧ k = 1 := by
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    exact ⟨by omega, by omega⟩
'''
(r/'SCALARS.lean.txt').write_text(s)
old=(r/'failed_attempt1/PUBLIC_PROOFS.lean.txt').read_text()
a=old[:old.index('theorem same_six_nine_zero_match_impossible')]
b=old[old.index('theorem same_six_nine_zero_match_impossible'):old.index('\n#print axioms')]
b=b.replace('same_six_nine_zero_match_impossible','same_six_nine_zero_match_returns_run')
b=b.replace('(hState : StateFrame U L i 6 14 9 1 0 0 1 1 1) : False := by', '''(hState : StateFrame U L i 6 14 9 1 0 0 1 1 1) :
    StateFrame U L (i + 1) 17 14 9 0 1 0 0 0 1 ∧
    P (i + 1) = 7 ∧ carry P (i + 1) = 1 ∧ Matched A V (i + 1) 7 ∧
    RunFrame U L (i + 2) ∧ P (i + 2) = 11 ∧
    carry P (i + 2) = 0 ∧ carry P (W - (i + 2)) = 1 ∧ Matched A V (i + 2) 4 := by''')
b=b.replace('obtain ⟨u18, t16, r14, q9, a0, b1, c1⟩ := six_nine_next_scalar','have rows := six_nine_next_scalar')
b=b[:b.index('  have plNext :')]+'''  have plNext : carry P (i + 1) = 1 := by rw [row_low P i, hPi, hPl]
  have pBack : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  rw [hPh] at pBack
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext, hPh] at ep
  have transfer := same_matched_ancestor_transfer A P V i 0 hA room hGrowA hAP (by decide) hMatch
  have matchNext : Matched A V (i + 1) (P (i + 1)) := by
    rcases transfer with normal | lowerMismatch | upperMismatch
    · exact ⟨by have balance := normal.1; omega, normal.2⟩
    · have balance := lowerMismatch.2.2.2.2.2
      omega
    · have balance := upperMismatch.2.2.2.2.2
      omega
  rcases rows with ⟨u17, t14, r9, q9, a0, b0, c1⟩ | ⟨u18, t16, r14, q9, a0, b1, c1⟩
  · have p7 : P (i + 1) = 7 := by omega
    rw [p7] at matchNext
    have nextState : StateFrame U L (i + 1) 17 14 9 0 1 0 0 0 1 :=
      ⟨u17, t14, r9, ulNext, tlNext, rlNext, by simpa only [Nat.add_assoc] using a0,
        by simpa only [Nat.add_assoc] using b0, by simpa only [Nat.add_assoc] using c1, future.2 q9⟩
    have after := same_seventeen_seven_match_returns_run A P U V W L (i + 1)
      hA hP hU hT hR hQ hB hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0
      hsmall hA0 p7 matchNext nextState
    refine ⟨nextState, p7, plNext, matchNext, ?_⟩
    simpa only [Nat.add_assoc] using after
  · have p8 : P (i + 1) = 8 := by omega
    rw [p8] at matchNext
    have nextState : StateFrame U L (i + 1) 18 16 14 0 1 0 0 1 1 :=
      ⟨u18, t16, r14, ulNext, tlNext, rlNext, by simpa only [Nat.add_assoc] using a0,
        by simpa only [Nat.add_assoc] using b1, by simpa only [Nat.add_assoc] using c1, future.2 q9⟩
    exact False.elim (same_matched_eight_cannot_have_state_eighteen A P U V W L (i + 1)
      hA hP hU hT hR hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hA0 p8 matchNext nextState)
'''
public=a+(r/'SEVENTEEN_PROOF.lean.txt').read_text()+'\n'+b
public+='\n#print axioms same_matched_eight_cannot_have_state_eighteen\n#print axioms same_seventeen_seven_match_returns_run\n#print axioms same_six_nine_zero_match_returns_run\nend P196.Research.SixNineZeroReturn\n'
(r/'PUBLIC_PROOFS.lean.txt').write_text(public)
prefix=(r/'SOURCE_PREFIX.lean.txt').read_text().replace('P196.Research.SixNineZeroObstruction','P196.Research.SixNineZeroReturn').replace('open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition','open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition P196.Research.FutureNineSevenTransition')
(r/'SOURCE_PREFIX.lean.txt').write_text(prefix)
(r/'SixNineZeroReturn.lean').write_text(prefix+s+'\n'+public)
for name in ['verify_three_stages.py','prepare_audit.py']:
 p=r/name;t=p.read_text().replace('SixNineZeroObstruction','SixNineZeroReturn').replace('len(groups)==4','len(groups)==6');p.write_text(t)
(r/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'ordered_parts':['SOURCE_PREFIX.lean.txt','SCALARS.lean.txt','PUBLIC_PROOFS.lean.txt'],'separator':'One LF between SCALARS and PUBLIC_PROOFS; final source is prefix + scalars + LF + public.'},indent=2)+'\n')
print((r/'SixNineZeroReturn.lean').stat().st_size)
