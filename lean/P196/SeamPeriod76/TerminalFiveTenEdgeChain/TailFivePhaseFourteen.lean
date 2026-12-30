import P196.SeamPeriod76.TerminalFiveTenEdgeChain.PhaseFourteenTailTen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

private theorem middle39_bound (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    ∀ x ∈ B ++ [3,9], x≤18 := by
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hx | rfl | rfl
  · exact hB x hx
  · decide
  · decide

private theorem middle39_zero (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    (norm 10 (10 :: (B ++ [3,9])) 1).2=0 := by
  have hA : ∀ x ∈ 10 :: B, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hB x hx
  have hc := norm_carry_le_one 10 (by decide) (10 :: B) 1 hA (by decide)
  have cd : (3+(norm 10 (10 :: B) 1).2)/10=0 := by omega
  change (norm 10 ((10 :: B) ++ [3,9]) 1).2=0
  rw [norm_append]
  change (9+(3+(norm 10 (10 :: B) 1).2)/10)/10=0
  rw [cd]

/-- The new fixed source block reaches the actual phase14 edge with a
terminal10. All words are the complete deterministic successors. -/
theorem tail5nine_phase14_accepted (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := tail5RepairMiddle (B ++ [3,9])
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (tail5RepairMiddle (B ++ [3,9]))))
  have hA : ∀ x ∈ 10 :: B, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hB x hx
  obtain ⟨D,hD,hform10⟩ := mid39104_phase10_suffix (10 :: B) hA
  have hK : tail5RepairMiddle (B ++ [3,9])=(10 :: B) ++ [3,9,10,4] := by
    simp [tail5RepairMiddle,List.append_assoc]
  have hQ10 : Q10=D ++ [0,1,1,4] := by
    dsimp only [Q10]
    rw [hK]
    exact hform10
  obtain ⟨E,hE,hform11⟩ := tailFour_011_suffix D hD
  have hC10 : ∀ x ∈ D ++ [0,1,1], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · exact hD x hx
    · decide
    · decide
    · decide
  have he10 := phase10_tail4_accepted (D ++ [0,1,1]) hC10
  have hn10 := ((accepted_iff_nextSeam 10 (by decide) _ _).mp he10).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn10
  rw [hform11] at hn10
  have hQ11 : nextSeam 10 Q10=E ++ [1,2,5] := by
    rw [hQ10]
    exact hn10.symm
  obtain ⟨F,z,hF,hz0,hz1,hform12⟩ := odd125_suffix E hE
  obtain ⟨G,hG,hform13⟩ := twelve_z4_suffix F z hF hz0 hz1
  have hC12 : ∀ x ∈ F ++ [z,4], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hF x hx
    · omega
    · decide
  have he12 := phase12_tail10_accepted (F ++ [z,4]) hC12
  have hn12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp he12).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn12
  rw [hform13] at hn12
  obtain ⟨H,hH,hform14⟩ := odd_zero_small5_tail10 G (z+4) hG (by omega)
  dsimp only
  change mwedgeOK 10 (localEdge 14
    (oddThirteenOut (nextSeam 12 (oddNineOut (nextSeam 10 Q10))))
    (nextSeam 14 (oddThirteenOut (nextSeam 12 (oddNineOut (nextSeam 10 Q10))))))=true
  rw [hQ11,hform12,← hn12,hform14]
  have he14 := phase14_tail10_accepted H hH
  have hn14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp he14).2
  rw [← hn14]
  exact he14

theorem tail5nine_eight_original_edges (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := tail5RepairMiddle (B ++ [3,9])
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    mwedgeOK 10 (localEdge 7 Q7 Q8)=true ∧
      mwedgeOK 10 (localEdge 8 Q8 Q9)=true ∧
      mwedgeOK 10 (localEdge 9 Q9 Q10)=true ∧
      mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
      mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true := by
  have hU := middle39_bound B hB
  have hzero := middle39_zero B hB
  obtain ⟨h7,h8,h9,h10,h11,h12,h13⟩ := tail5repair_seven_original_edges (B ++ [3,9]) hU hzero
  exact ⟨h7,h8,h9,h10,h11,h12,h13,tail5nine_phase14_accepted B hB⟩

theorem tail5nine_eight_width18 (B : List Nat) (hB : ∀ x ∈ B, x≤18)
    (hlen : B.length=10) :
    let K := tail5RepairMiddle (B ++ [3,9])
    let Q7 := incomingTail 16 5 K
    let Q8 := tailOut 16 5 K
    let Q9 := tailTenOut (tailOutCore 16 5 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    Q7.length=18 ∧ Q8.length=18 ∧ Q9.length=18 ∧ Q10.length=18 ∧
      Q11.length=18 ∧ Q12.length=18 ∧ Q13.length=18 ∧ Q14.length=18 ∧
      (nextSeam 14 Q14).length=18 := by
  have hU := middle39_bound B hB
  have hzero := middle39_zero B hB
  have hlenU : (B ++ [3,9]).length=12 := by simp [hlen]
  obtain ⟨w7,w8,w9,w10,w11,w12,w13,w14⟩ :=
    tail5repair_seven_width18 (B ++ [3,9]) hU hlenU hzero
  have h14 := tail5nine_phase14_accepted B hB
  have w15 := (accepted_width_eq 14 (by decide) _ _ h14).trans w14
  exact ⟨w7,w8,w9,w10,w11,w12,w13,w14,w15⟩

#print axioms tail5nine_phase14_accepted
#print axioms tail5nine_eight_original_edges
#print axioms tail5nine_eight_width18

end N76FlexibleCaps
