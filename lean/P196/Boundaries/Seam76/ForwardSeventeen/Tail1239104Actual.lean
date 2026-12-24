import P196.Boundaries.Seam76.ForwardSeventeen.TailFifteenSixteenRefined

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- Exact right propagation through the computed original successors. This
statement does not assert acceptance at the intervening odd left boundaries. -/
theorem suffix1239104_phase15_shape (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1,2,3,9,10,4])))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q15 := nextSeam 14 (oddThirteenOut Q13)
    ∃ J p r, (∀ x ∈ J, x≤18) ∧ 13≤p ∧ p≤17 ∧ 9≤r ∧ r≤10 ∧
      Q15=J ++ [p,r,4] := by
  obtain ⟨D,hD,hform10⟩ := mid1239104_phase10_suffix A hA
  obtain ⟨E,hE,hform11⟩ := tailFour_314011_suffix D hD
  have hC10 : ∀ x ∈ D ++ [3,14,0,1,1], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl | rfl
    · exact hD x hx
    all_goals decide
  have he10 := phase10_tail4_accepted (D ++ [3,14,0,1,1]) hC10
  have hn10 := ((accepted_iff_nextSeam 10 (by decide) _ _).mp he10).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn10
  rw [hform11] at hn10
  obtain ⟨F,z,hF,hz0,hz1,hform12⟩ := odd85125_suffix E hE
  obtain ⟨G,s,hG,hs0,hs1,hform13⟩ := twelve_z1024_suffix F z hF hz0 hz1
  have hC12 : ∀ x ∈ F ++ [z,10,2,4], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl
    · exact hF x hx
    · omega
    all_goals decide
  have he12 := phase12_tail10_accepted (F ++ [z,10,2,4]) hC12
  have hn12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp he12).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn12
  rw [hform13] at hn12
  obtain ⟨H,w,v,hH,hcase,hform14⟩ := odd_s365_coupled G s hG hs0 hs1
  obtain ⟨J,p,r,hJ,hp0,hp1,hr0,hr1,hform15⟩ := fourteen_wv12_suffix H w v hH hcase
  have hC14 : ∀ x ∈ H ++ [w,v,12], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · exact hH x hx
    · rcases hcase with h | h <;> omega
    · rcases hcase with h | h <;> omega
    · decide
  have he14 := phase14_tail10_accepted (H ++ [w,v,12]) hC14
  have hn14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp he14).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn14
  rw [hform15] at hn14
  dsimp only
  rw [hform10,← hn10,hform12,← hn12,hform14,← hn14]
  exact ⟨J,p,r,hJ,hp0,hp1,hr0,hr1,rfl⟩

/-- The coupled phase15 suffix forces the full phase17 source to have a
last coefficient0 or1. No independent carry choice is introduced. -/
theorem suffix1239104_phase17_tail (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1,2,3,9,10,4])))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q15 := nextSeam 14 (oddThirteenOut Q13)
    ∃ E z, (∀ x ∈ E, x≤18) ∧ z≤1 ∧
      nextSeam 16 (nextSeam 15 Q15)=E ++ [z] := by
  obtain ⟨J,p,r,hJ,hp0,hp1,hr0,hr1,hshape⟩ := suffix1239104_phase15_shape A hA
  obtain ⟨D,q,hD,hq,h15⟩ := phase15_large_small4_suffix J p r hJ hp0 hp1 hr0 hr1
  have hR : ∀ x ∈ D ++ [q], x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · have := List.mem_singleton.mp hx
      rcases hq with h | h <;> omega
  obtain ⟨E,z,hE,hz,h16⟩ := phase16_910_suffix (D ++ [q]) hR
  dsimp only
  rw [hshape,h15]
  exact ⟨E,z,hE,hz,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h16⟩

#print axioms suffix1239104_phase15_shape
#print axioms suffix1239104_phase17_tail

end N76FlexibleCaps
