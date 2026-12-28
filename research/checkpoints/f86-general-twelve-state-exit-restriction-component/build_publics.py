from pathlib import Path
import json
p=Path(__file__).resolve().parent
old=Path('/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.lean').read_text()
start=old.index('  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩')
end=old.index('  have rows := one_next_rows_scalar',start)
bridge0=old[start:end];bridge=bridge0
ops=[
 ('  have ulNext : carry U (i + 1) = 0', '  have ulNext : carry U (i + 1) = 1'),
 ('  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1', '  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0'),
 ('  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0', '  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1'),
 ('  have emitT : T U L (i + 1) = U (i + 1) % 10 +', '  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +'),
 ('simpa only [T, ulNext, Nat.add_zero]', 'simpa only [T, ulNext]')]
for a,b in ops:assert bridge.count(a)==1;bridge=bridge.replace(a,b)
inverse=bridge
for a,b in reversed(ops):assert inverse.count(b)==1;inverse=inverse.replace(b,a)
assert inverse==bridge0
(p/'ROW_BRIDGE_ADAPTATION.json').write_text(json.dumps({'schema':1,'supplier':'reference/UpperOne.lean','old_prefix':bridge0,'new_prefix':bridge,'operations':[{'old':a,'new':b}for a,b in ops]},indent=2)+'\n')
first='''theorem same_twelve_state_next_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : StateFrame U L i 12 4 9 0 0 0 0 1 1) :
    TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
'''+bridge+'''  have rows := twelve_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

'''
(p/'FIRST_PUBLIC.lean.txt').write_text(first)
second='''theorem same_two_base_three_eight_port
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2) (hMatch : Matched A V i 3) (hU8 : U (i + 1) = 8) :
    P (i + 1) = 6 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0 ∧
    Matched A V (i + 1) 3 := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0, hU8] at ep
  have pSmall : 2 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  have pPorts := two_eight_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have transfer := same_matched_ancestor_transfer A P V i 3 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have no15 := three_base_excludes_fifteen (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have p6 : P (i + 1) = 6 := by omega
  have ph0 : carry P (W - (i + 1)) = 0 := by omega
  refine ⟨p6, pl0, ph0, ?_⟩
  rcases transfer with normal | lowerMismatch | upperMismatch
  · exact ⟨by have balance := normal.1; omega, normal.2⟩
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

'''
(p/'SECOND_PUBLIC.lean.txt').write_text(second)
third='''theorem same_six_tail_reflected_zero
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hPi : P i = 6) (hUi : U i = 8) (hTi : T U L i = 18)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1) :
    carry (R U L) (L - (i + 1)) = 0 := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0] at ep
  have pSmall : 6 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  have upper : U (i + 1) ≤ 16 := by
    have hm := Nat.mod_lt (P (i + 1)) (show 0 < 10 by decide)
    omega
  have ul0 : carry U (i + 1) = 0 := by rw [row_low U i, hUi, hUl]
  have tl1 : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, hTi, hTl]
  have uh : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
    rw [hUh] at he
    exact he.symm
  have th : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [hTh] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ul0, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tl1] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have zero := six_tail_reflected_zero (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) upper
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) uh th emitT emitR
  have hr : carry (R U L) (L - (i + 1)) =
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
    row_high (R U L) L (i + 1) hR (by omega)
  exact hr.trans zero

'''
(p/'THIRD_PUBLIC.lean.txt').write_text(third)
ancestor=Path('/workspace/scratch/uniform-alternate-nine-successor-0001/ANCESTOR_SIGNATURE.lean.txt').read_text()
ancestor=ancestor.replace(' L i base : Nat)', ' L i : Nat)').replace('(hi : i + 1 < V)', '(hi : i < V)')
(p/'ANCESTOR_SIGNATURE.lean.txt').write_text(ancestor)
fourth='theorem same_twelve_matched_excludes_fifteen\n'+ancestor+'''    (hA0 : A 0 ≤ 9) (hPi : P i = 2) (hMatch : Matched A V i 3)
    (hRun : StateFrame U L i 12 4 9 0 0 0 0 1 1) :
    TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    Q U L (i + 1) ≠ 15 ∧ Q U L (i + 1) ≠ 16 ∧
    (Q U L (i + 1) ≠ 9 → Q U L (i + 1) = 14 ∧ U (i + 1) = 8 ∧
      P (i + 1) = 6 ∧ Matched A V (i + 1) 3 ∧
      carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0) := by
  have room := matched_terminal_room A V i 3 hi hA0 hGrowA hMatch
  obtain ⟨rows, ul, tl, _rl, _preserve⟩ := same_twelve_state_next_rows U L i
    hU hT hR hQ hB (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have exitPort (hExit : Q U L (i + 1) ≠ 9) :
      Q U L (i + 1) = 14 ∧ U (i + 1) = 8 ∧ P (i + 1) = 6 ∧
      Matched A V (i + 1) 3 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0 := by
    have digits : U (i + 1) = 8 ∧ T U L (i + 1) = 18 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h <;> omega
    obtain ⟨p6, pl0, ph0, matched⟩ := same_two_base_three_eight_port A P U V W i hA hP hWV room
      hGrowA hGrowP hAP hPU hPi hMatch digits.1
    have roomNext := matched_terminal_room A V (i + 1) 3 room hA0 hGrowA matched
    have zero : carry (R U L) (L - (i + 2)) = 0 := by
      simpa only [Nat.add_assoc] using same_six_tail_reflected_zero P U W L (i + 1)
        hP hU hT hR hLW (by omega) hGrowP hPU hU0 hT0 p6 digits.1 digits.2.1 ul tl
        digits.2.2.1 digits.2.2.2
    have q14 : Q U L (i + 1) = 14 := by
      rcases rows with h | h | h | h | h | h <;> omega
    exact ⟨q14, digits.1, p6, matched, pl0, ph0⟩
  refine ⟨rows, ?_, ?_, exitPort⟩
  · intro q15
    have h := exitPort (by omega)
    omega
  · intro q16
    rcases rows with h | h | h | h | h | h <;> omega

'''
(p/'FOURTH_PUBLIC.lean.txt').write_text(fourth)
tail='''#print axioms same_twelve_state_next_rows
#print axioms same_two_base_three_eight_port
#print axioms same_six_tail_reflected_zero
#print axioms same_twelve_matched_excludes_fifteen
end P196.Research.TwelveStateExitRestriction
'''
(p/'SOURCE_SUFFIX.lean.txt').write_text(tail)
parts=['SOURCE_PREFIX.lean.txt','SCALARS.lean.txt','FIRST_PUBLIC.lean.txt','SECOND_PUBLIC.lean.txt','THIRD_PUBLIC.lean.txt','FOURTH_PUBLIC.lean.txt','SOURCE_SUFFIX.lean.txt']
(p/'TwelveStateExitRestriction.lean').write_text(''.join((p/f).read_text()for f in parts))
(p/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'schema':1,'ordered_parts':parts,'operation':'UTF-8 concatenate exactly; no inserted separators','source':'TwelveStateExitRestriction.lean'},indent=2)+'\n')
print((p/'TwelveStateExitRestriction.lean').stat().st_size)
