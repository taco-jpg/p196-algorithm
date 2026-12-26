import P196.Boundaries.Seam76.SevenEdgeLimit.PhaseTwelveBarrier
import P196.Boundaries.Seam76.SevenEdgeLimit.PhaseNineEleven

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

theorem tail7_phase11_accepted (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hlo : (norm 10 A 1).2=0)
    (hhi : (norm 10 (A ++ [3]).reverse 0).2=1) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 7 (A ++ [3])))
    mwedgeOK 10 (localEdge 11 (nextSeam 10 Q10) (oddNineOut (nextSeam 10 Q10))) = true := by
  obtain ⟨B,h,z,hB,hh0,hh1,hz0,hz1,he,hshape⟩ := tail7_phase10_next_shape A hA hlo hhi
  dsimp only
  rw [hshape]
  exact FrameTransport.phase11_head_tail_accepted h z B (by omega) (by omega) (by omega) hB

theorem tail7_five_original_edges (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hlo : (norm 10 A 1).2=0)
    (hhi : (norm 10 (A ++ [3]).reverse 0).2=1) :
    let K := A ++ [3]
    let Q9 := tailTenOut (tailOutCore 16 7 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    mwedgeOK 10 (localEdge 7 (incomingTail 16 7 K) (tailOut 16 7 K)) = true ∧
    mwedgeOK 10 (localEdge 8 (tailOut 16 7 K) Q9) = true ∧
    mwedgeOK 10 (localEdge 9 Q9 Q10) = true ∧
    mwedgeOK 10 (localEdge 10 Q10 Q11) = true ∧
    mwedgeOK 10 (localEdge 11 Q11 (oddNineOut Q11)) = true := by
  obtain ⟨h7,h8,h9,h10⟩ := tail7_four_original_edges A hA hlo hhi
  exact ⟨h7,h8,h9,h10,tail7_phase11_accepted A hA hlo hhi⟩

theorem tail7_five_width18 (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hlen : A.length=14) (hlo : (norm 10 A 1).2=0)
    (hhi : (norm 10 (A ++ [3]).reverse 0).2=1) :
    let K := A ++ [3]
    let Q9 := tailTenOut (tailOutCore 16 7 K)
    let Q10 := oddNineOut Q9
    let Q11 := nextSeam 10 Q10
    (incomingTail 16 7 K).length=18 ∧ (tailOut 16 7 K).length=18 ∧ Q9.length=18 ∧
      Q10.length=18 ∧ Q11.length=18 ∧ (oddNineOut Q11).length=18 := by
  obtain ⟨h7,h8,h9,h10,h11⟩ := tail7_five_original_edges A hA hlo hhi
  have hk : (A ++ [3]).length=15 := by simp [hlen]
  obtain ⟨w7,w8,w9⟩ := adjustable_width18 16 7 (A ++ [3]) hk
  have w10 := (accepted_width_eq 9 (by decide) _ _ h9).trans w9
  have w11 := (accepted_width_eq 10 (by decide) _ _ h10).trans w10
  have w12 := (accepted_width_eq 11 (by decide) _ _ h11).trans w11
  exact ⟨w7,w8,w9,w10,w11,w12⟩

/-- The repaired branch passes phase11 but its exact next source cannot
pass phase12. This excludes this two-port refinement only. -/
theorem tail7_phase12_impossible (A Z : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hlo : (norm 10 A 1).2=0)
    (hhi : (norm 10 (A ++ [3]).reverse 0).2=1) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 7 (A ++ [3])))
    mwedgeOK 10 (localEdge 12 (oddNineOut (nextSeam 10 Q10)) Z) ≠ true := by
  obtain ⟨B,h,z,hB,hh0,hh1,hz0,hz1,he,hshape⟩ := tail7_phase10_next_shape A hA hlo hhi
  have hC : ∀ x ∈ h :: B, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hB x hx
  dsimp only
  rw [hshape]
  exact odd6_7_phase12_impossible (h :: B) Z z hC hz0 hz1

#print axioms tail7_phase11_accepted
#print axioms tail7_five_original_edges
#print axioms tail7_five_width18
#print axioms tail7_phase12_impossible

end N76FlexibleCaps
