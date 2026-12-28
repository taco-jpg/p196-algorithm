from pathlib import Path
import json
p=Path(__file__).resolve().parent
old=Path('/workspace/scratch/uniform-one-reentry-nine-0001/OneReentryNine.lean').read_text()
common=(p/'COMMON_SIGNATURE.lean.txt').read_text()
ancestor=(p/'ANCESTOR_SIGNATURE.lean.txt').read_text()
start=old.index('  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩')
end=old.index('  obtain ⟨u9, t9, r9, q9, uh1, th1, rh0⟩',start)
bridge=old[start:end]
(p/'ROW_BRIDGE_REUSE.json').write_text(json.dumps({'supplier':'reference/OneReentry.lean','start_marker':old[start:old.index('\n',start)],'end_marker':'  obtain ⟨u9, t9, r9, q9, uh1, th1, rh0⟩','exact_body':bridge,'operation':'Whole exact body reuse; current StateFrame digits differ but the derived next low carries are the same.'},indent=2)+'\n')
first='theorem same_alternate_nine_next_rows\n'+common+'''    (hPi : P i = 2 ∨ P i = 7 ∨ P i = 11 ∨ P i = 16)
    (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0) :
    AlternateNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 1 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega)] at ep
  have upper := incoming_phase_upper (P i) (P (i + 1)) (carry P (i + 1))
    (carry P (W - (i + 1))) (U (i + 1)) hPi
    (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)) ep
'''+bridge+'''  have rows := alternate_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) upper
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

'''
(p/'FIRST_PUBLIC.lean.txt').write_text(first)
second='theorem same_alternate_two_eleven_returns_nine\n'+common+'''    (hPi : P i = 2 ∨ P i = 11)
    (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0) :
    StateFrame U L (i + 1) 9 9 9 0 0 1 1 1 0 := by
  have pValues : P i = 2 ∨ P i = 7 ∨ P i = 11 ∨ P i = 16 := by omega
  obtain ⟨rows, ul, tl, rl, preserve⟩ := same_alternate_nine_next_rows P U W L i
    hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall pValues hRun
  have upper := (same_two_or_eleven_next_bound P U W i hP hi hGrowP hPU hPi).1
  rcases rows with h | h | h | h | h | h | h
  · obtain ⟨u9, t9, r9, q9, uh, th, rh⟩ := h
    exact ⟨u9, t9, r9, ul, tl, rl, uh, th, rh, preserve q9⟩
  all_goals omega

'''
(p/'SECOND_PUBLIC.lean.txt').write_text(second)
third='theorem same_alternate_matched_seven_exit_port\n'+ancestor+'''    (hPi : P i = 7) (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0)
    (hBase : base = 1 ∨ base = 6) (hMatched : Matched A V i base)
    (hExit : Q U L (i + 1) ≠ 9) :
    U (i + 1) = 16 ∧ P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧
    carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) (9 - base) ∧
    ((T U L (i + 1) = 13 ∧ R U L (i + 1) = 6 ∧ Q U L (i + 1) = 14 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
        carry (R U L) (L - (i + 2)) = 1) ∨
      (T U L (i + 1) = 13 ∧ R U L (i + 1) = 7 ∧ Q U L (i + 1) = 15 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 0) ∨
      (T U L (i + 1) = 13 ∧ R U L (i + 1) = 7 ∧ Q U L (i + 1) = 16 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 1)) := by
  have rows := (same_alternate_nine_next_rows P U W L i hP hU hT hR hQ hB hLW (by omega)
    hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall (Or.inr (Or.inl hPi)) hRun).1
  have u16 := alternate_exit_is_sixteen _ _ _ _ _ _ _ rows hExit
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 :=
    row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0, u16] at ep
  have psmall : 7 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt psmall] at ep
  have pPorts := seven_sixteen_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP (by omega) hMatched
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have no18 := matched_one_six_excludes_eighteen base (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    hBase (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have p9 : P (i + 1) = 9 := by omega
  have ph0 : carry P (W - (i + 1)) = 0 := by omega
  have matchNext : Matched A V (i + 1) (9 - base) := by
    rcases transfer with normal | lowerMismatch | upperMismatch
    · exact ⟨by have balance := normal.1; omega, normal.2⟩
    · have balance := lowerMismatch.2.2.2.2.2
      omega
    · have balance := upperMismatch.2.2.2.2.2
      omega
  refine ⟨u16, p9, pl0, ph0, matchNext, ?_⟩
  rcases rows with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)
  · omega

'''
(p/'THIRD_PUBLIC.lean.txt').write_text(third)
fourth='theorem same_alternate_upper_sixteen_returns_matched\n'+ancestor.replace(' L i base : Nat)', ' L i : Nat)')+'''    (hPi : P i = 16) (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0)
    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1) :
    (StateFrame U L (i + 1) 9 9 9 0 0 1 1 1 0 ∧ P (i + 1) = 2 ∧
      Matched A V (i + 1) 3) ∨
    (StateFrame U L (i + 1) 14 9 9 0 0 1 1 1 0 ∧ P (i + 1) = 7 ∧
      Matched A V (i + 1) 8) := by
  obtain ⟨rows, ul, tl, rl, preserve⟩ := same_alternate_nine_next_rows P U W L i
    hP hU hT hR hQ hB hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
    (Or.inr (Or.inr (Or.inr hPi))) hRun
  have epA := row_grow A V i hA hi hGrowA
  rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at epA
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at epA
  have pSmall : P (i + 1) ≤ 9 := by
    have hm := Nat.mod_lt (A (i + 1)) (show 0 < 10 by decide)
    omega
  have pl1 : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl1] at ep
  have hm : (16 + carry P (W - (i + 1))) % 10 = 6 + carry P (W - (i + 1)) := by omega
  rw [hm] at ep
  obtain ⟨upper, port9, port14⟩ := upper_sixteen_small_incoming (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) pSmall pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have backA : 1 = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    have he : carry A (V - (i + 1)) =
        (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
    rw [hAh] at he
    exact he
  have aBit := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have aBound := hA.2.2.1 (i + 1) hi
  have adiv := Nat.mod_add_div (A (i + 1)) 10
  have aLow : carry A (i + 2) = A (i + 1) / 10 := by
    simpa only [hAl, Nat.add_zero] using row_low A (i + 1)
  rcases rows with h | h | h | h | h | h | h
  · obtain ⟨u9, t9, r9, q9, uh, th, rh⟩ := h
    have p2 := (port9 u9).1
    refine Or.inl ⟨⟨u9, t9, r9, ul, tl, rl, uh, th, rh, preserve q9⟩, p2, ?_⟩
    constructor
    · rw [hAh]
      omega
    · rw [hAh]
      change carry A (i + 2) = 1
      omega
  · obtain ⟨u14, t9, r9, q9, uh, th, rh⟩ := h
    have p7 := (port14 u14).1
    refine Or.inr ⟨⟨u14, t9, r9, ul, tl, rl, uh, th, rh, preserve q9⟩, p7, ?_⟩
    constructor
    · rw [hAh]
      omega
    · rw [hAh]
      change carry A (i + 2) = 1
      omega
  all_goals omega

'''
(p/'FOURTH_PUBLIC.lean.txt').write_text(fourth)
parts=['SOURCE_PREFIX.lean.txt','SCALARS.lean.txt','FIRST_PUBLIC.lean.txt','SECOND_PUBLIC.lean.txt','THIRD_PUBLIC.lean.txt','FOURTH_PUBLIC.lean.txt']
tail='''#print axioms same_alternate_nine_next_rows
#print axioms same_alternate_two_eleven_returns_nine
#print axioms same_alternate_matched_seven_exit_port
#print axioms same_alternate_upper_sixteen_returns_matched
end P196.Research.AlternateNineSuccessor
'''
(p/'SOURCE_SUFFIX.lean.txt').write_text(tail);parts.append('SOURCE_SUFFIX.lean.txt')
(p/'AlternateNineSuccessor.lean').write_text(''.join((p/f).read_text() for f in parts))
(p/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'schema':1,'ordered_parts':parts,'operation':'UTF-8 concatenate exactly; no inserted separators','source':'AlternateNineSuccessor.lean'},indent=2)+'\n')
print(len((p/'AlternateNineSuccessor.lean').read_bytes()))
