import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFivePhaseFourteen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! A shared assembly of the already proved right-boundary lemmas. This
replaces dependence on a particular leading coefficient in the source family;
the suffix normalization and its complete discarded coefficients are imported. -/

private theorem phase14_after_0114 (D : List Nat) (hD : ∀ x ∈ D, x≤18) :
    let Q10 := D ++ [0,1,1,4]
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true := by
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
  rw [← hn10,hform12,← hn12,hform14]
  have he14 := phase14_tail10_accepted H hH
  have hn14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp he14).2
  rw [← hn14]
  exact he14

/-- A bounded word with the specified complete right suffix and head5 or6
supplies all five original edges10..14. No carry or intermediate word is free. -/
theorem head5to6_0114_five_edges (D : List Nat) (hD : ∀ x ∈ D, x≤18)
    (hhead : 5≤(D ++ [0,1,1,4]).headD 0 ∧ (D ++ [0,1,1,4]).headD 0≤6) :
    let Q10 := D ++ [0,1,1,4]
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
      mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
      mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
      mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
      mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true := by
  cases D with
  | nil => simp only [List.nil_append,List.headD_cons] at hhead; omega
  | cons h P =>
    have hh : 5≤h ∧ h≤6 := by simpa only [List.cons_append,List.headD_cons] using hhead
    have hP : ∀ x ∈ P, x≤18 := fun x hx => hD x (List.mem_cons_of_mem _ hx)
    have hP0 : ∀ x ∈ P ++ [0], x≤18 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hP x hx
      · have := List.mem_singleton.mp hx
        omega
    obtain ⟨E,hlenE,hE,he10,hn10⟩ := phase10_pair1_4_next h 1 (P ++ [0]) hh.1 hh.2 (by decide) hP0
    simp only [List.append_assoc,List.cons_append,List.nil_append] at he10 hn10
    have hE2 : ∀ x ∈ E ++ [2], x≤18 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hE x hx
      · have := List.mem_singleton.mp hx
        omega
    have he11 := FrameTransport.phase11_head_tail_accepted (h+6) 5 (E ++ [2])
      (by omega) (by omega) (by decide) hE2
    simp only [List.append_assoc] at he11
    have hC : ∀ x ∈ (h+6) :: E, x≤18 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hE x hx
    obtain ⟨F,hF,hform12⟩ := odd_small5_tail10 ((h+6) :: E) 2 hC (by decide)
    simp only [List.cons_append] at hform12
    have he12 := phase12_tail10_accepted F hF
    have hn12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp he12).2
    have he13 := phase13_after_small_pair (h+6) 2 E (by omega) (by omega)
      (by decide) (by decide) hE
    dsimp only
    refine ⟨?_,?_,?_,?_,phase14_after_0114 (h :: P) hD⟩
    · simpa only [hn10,List.cons_append] using he10
    · simpa only [hn10,List.cons_append] using he11
    · simp only [List.cons_append,hn10,hform12]
      rw [← hn12]
      exact he12
    · simpa only [hn10,List.cons_append] using he13

#print axioms head5to6_0114_five_edges

end N76FlexibleCaps
