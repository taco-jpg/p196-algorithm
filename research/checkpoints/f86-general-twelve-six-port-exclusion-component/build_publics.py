from pathlib import Path
import json
p=Path(__file__).resolve().parent
old=Path('/workspace/scratch/uniform-twelve-state-exit-0001/TwelveStateExitRestriction.lean').read_text()
a=old.index('  have uh :',old.index('theorem same_six_tail_reflected_zero'));b=old.index('\ntheorem same_twelve_matched_excludes_fifteen',a)
body=old[a:b]
first='''theorem same_reflected_r_zero_from_upper_sixteen
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 1 < L) (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (upper : U (i + 1) ≤ 16)
    (ul0 : carry U (i + 1) = 0) (tl1 : carry (T U L) (i + 1) = 1)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1) :
    carry (R U L) (L - (i + 1)) = 0 := by
'''+body+'\n'
(p/'FIRST_PUBLIC.lean.txt').write_text(first)
(p/'TAIL_BODY_REUSE.json').write_text(json.dumps({'schema':1,'supplier':'reference/Twelve.lean','source_theorem':'same_six_tail_reflected_zero','exact_body':body,'operation':'Exact whole proof suffix reused with its already-derived scalar premises exposed as this generic API.'},indent=2)+'\n')
second='''theorem same_two_base_three_six_port
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2) (hMatch : Matched A V i 3) (hU6 : U (i + 1) = 6) :
    carry P (i + 1) = 0 ∧
    ((P (i + 1) = 4 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 1) ∨
      (P (i + 1) = 13 ∧ carry P (W - (i + 1)) = 1 ∧ A (i + 1) = 9 ∧
        carry A (i + 2) = 0 ∧ carry A (V - (i + 2)) = 1)) := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0, hU6] at ep
  have pSmall : 2 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  have pPorts := two_six_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have transfer := same_matched_ancestor_transfer A P V i 3 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have ports := base_three_four_thirteen_ports (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    backA transfer (by omega)
  refine ⟨pl0, ?_⟩
  rcases ports with ⟨p4, balance, matched⟩ | ⟨p13, a9, low0, delta1⟩
  · exact Or.inl ⟨p4, by omega, balance, matched⟩
  · exact Or.inr ⟨p13, by omega, a9, low0, delta1⟩

'''
(p/'SECOND_PUBLIC.lean.txt').write_text(second)
a=old.index('theorem same_twelve_matched_excludes_fifteen')+len('theorem same_twelve_matched_excludes_fifteen');b=old.index(' := by',a);parent_header=old[a:b]
cut=parent_header.index(' :\n    TwelveNextRows');telescope=parent_header[:cut];conclusion=parent_header[cut+3:]
header=telescope+' :\n    ('+conclusion.strip()+') ∧ U (i + 1) ≠ 6'
third='theorem same_twelve_matched_excludes_six_and_fifteen'+header+''' := by
  have prior := same_twelve_matched_excludes_fifteen A P U V W L i hA hP hU hT hR hQ hB
    hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hRun
  refine ⟨prior, ?_⟩
  intro u6
  have room := matched_terminal_room A V i 3 hi hA0 hGrowA hMatch
  have rows := prior.1
  have digits : T U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
    rcases rows with h | h | h | h | h | h <;> omega
  obtain ⟨_pl0, ports⟩ := same_two_base_three_six_port A P U V W i hA hP hWV room
    hGrowA hGrowP hAP hPU hPi hMatch u6
  have pValues : P (i + 1) = 4 ∨ P (i + 1) = 13 := by
    rcases ports with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have roomNext : i + 2 < V := by
    rcases ports with ⟨_, _, matched⟩ | ⟨_, _, _, low0, _⟩
    · have nextRoomProof := matched_terminal_room A V (i + 1) 1 room hA0 hGrowA matched
      omega
    · have notLast : i + 2 ≠ V := by
        intro edge
        have bad : carry A V = 0 := by simpa only [edge] using low0
        omega
      omega
  obtain ⟨ui, ti, _ri, uli, tli, _rli, _uh, _th, _rh, _frame⟩ := hRun
  have ul1 : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tl0 : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have ulNext : carry U (i + 2) = 0 := by
    have h := row_low U (i + 1)
    rw [u6, ul1] at h
    exact h
  have tlNext : carry (T U L) (i + 2) = 1 := by
    have h := row_low (T U L) (i + 1)
    rw [digits.1, tl0] at h
    exact h
  have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have ep := row_grow P W (i + 1) hP (by omega) hGrowP
  change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
      (P (i + 1) + carry P (W - (i + 2))) % 10 at ep
  rw [hPU (i + 2) (by omega)] at ep
  have upper : U (i + 2) ≤ 14 := by
    have hm := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (show 0 < 10 by decide)
    rcases pValues with p4 | p13 <;> omega
  have zero : carry (R U L) (L - (i + 2)) = 0 := by
    simpa only [Nat.add_assoc] using same_reflected_r_zero_from_upper_sixteen U L (i + 1)
      hU hT hR (by omega) hU0 hT0 (by simpa only [Nat.add_assoc] using Nat.le_trans upper (show 14 ≤ 16 by decide))
      ulNext tlNext digits.2.1 digits.2.2.1
  omega

'''
(p/'THIRD_PUBLIC.lean.txt').write_text(third)
(p/'PARENT_TYPE_PRESERVATION.json').write_text(json.dumps({'schema':1,'supplier':'reference/Twelve.lean','parent_theorem':'same_twelve_matched_excludes_fifteen','parent_header':parent_header,'current_header':header,'exact_telescope':telescope,'entire_parent_conclusion':conclusion,'added_conclusion':'U (i + 1) ≠ 6','operation':'Retain the exact telescope and the whole prior conclusion as the first conjunct.'},indent=2)+'\n')
tail='''#print axioms same_reflected_r_zero_from_upper_sixteen
#print axioms same_two_base_three_six_port
#print axioms same_twelve_matched_excludes_six_and_fifteen
end P196.Research.TwelveSixPortExclusion
'''
(p/'SOURCE_SUFFIX.lean.txt').write_text(tail)
parts=['SOURCE_PREFIX.lean.txt','COPIED_TAIL_SCALAR.lean.txt','INCOMING_SCALAR.lean.txt','ANCESTOR_SCALAR.lean.txt','FIRST_PUBLIC.lean.txt','SECOND_PUBLIC.lean.txt','THIRD_PUBLIC.lean.txt','SOURCE_SUFFIX.lean.txt']
(p/'TwelveSixPortExclusion.lean').write_text(''.join((p/f).read_text()for f in parts))
(p/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'schema':1,'ordered_parts':parts,'operation':'UTF-8 concatenate exactly; no inserted separators','source':'TwelveSixPortExclusion.lean'},indent=2)+'\n')
print((p/'TwelveSixPortExclusion.lean').stat().st_size)
