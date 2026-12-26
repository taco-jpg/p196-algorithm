import P196.Boundaries.Seam76.SevenEdgeLimit.PhaseTenPair13

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

private theorem odd_head12 (Z : List Nat) (hZ : ∀ x ∈ Z, x ≤ 18) :
    (oddNineOut (12 :: Z)).headD 0 = 5 + (norm 10 Z.reverse 0).2 := by
  have hc := norm_carry_le_one 10 (by decide) Z.reverse 0
    (fun x hx => hZ x (List.mem_reverse.mp hx)) (by decide)
  have hm : (12+(norm 10 Z.reverse 0).2)%10=2+(norm 10 Z.reverse 0).2 := by omega
  unfold oddNineOut
  simp only [List.reverse_cons,norm_append,norm,Prod.fst,Prod.snd]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.zipWith_cons_cons,List.headD_cons]
  rw [hm]
  omega

/-- Two actual incoming ports suffice for the terminal7 branch to reach
phase11 with a large head and small tail. No independent carry is selected. -/
theorem tail7_phase10_next_shape (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hlo : (norm 10 A 1).2=0)
    (hhi : (norm 10 (A ++ [3]).reverse 0).2=1) :
    let Q := oddNineOut (tailTenOut (tailOutCore 16 7 (A ++ [3])))
    ∃ B h z, (∀ x ∈ B, x ≤ 18) ∧ 11 ≤ h ∧ h ≤ 12 ∧ 6 ≤ z ∧ z ≤ 7 ∧
      mwedgeOK 10 (localEdge 10 Q (nextSeam 10 Q)) = true ∧
      nextSeam 10 Q = h :: (B ++ [z]) := by
  let K := A ++ [3]
  let Q9 := tailTenOut (tailOutCore 16 7 K)
  let Q := oddNineOut Q9
  have hK : ∀ x ∈ K, x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · have := List.mem_singleton.mp hx
      omega
  have hcK : (norm 10 K 1).2=0 := by
    rw [show K=A++[3] by rfl,norm_append,hlo]
    rfl
  obtain ⟨T,hlenT,hT,hQ9⟩ := adjustable_phase9_shape 7 (by decide) (by decide) K hK
  change (norm 10 K.reverse 0).2=1 at hhi
  rw [hhi,hcK] at hQ9
  change Q9=12 :: (T ++ [6]) at hQ9
  have hT6 : ∀ x ∈ T ++ [6], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhQ : 5 ≤ Q.headD 0 ∧ Q.headD 0 ≤ 6 := by
    change 5 ≤ (oddNineOut Q9).headD 0 ∧ (oddNineOut Q9).headD 0 ≤ 6
    rw [hQ9,odd_head12 _ hT6]
    have hc := norm_carry_le_one 10 (by decide) (T ++ [6]).reverse 0
      (fun x hx => hT6 x (List.mem_reverse.mp hx)) (by decide)
    omega
  obtain ⟨R,x,hR,hx0,hx1,hQr⟩ := mid3_phase10_shape A hA hlo
  change Q=R++[x,13] at hQr
  cases R with
  | nil =>
    rw [hQr] at hhQ
    change 5 ≤ x ∧ x ≤ 6 at hhQ
    omega
  | cons h P =>
    have hh : 5 ≤ h ∧ h ≤ 6 := by simpa only [hQr,List.cons_append,List.headD_cons] using hhQ
    have hP : ∀ y ∈ P, y ≤ 18 := by
      intro y hy
      exact hR y (List.mem_cons_of_mem _ hy)
    obtain ⟨B,hlenB,hB,he,hn⟩ := phase10_pair13_next h x P hh.1 hh.2 hx0 hx1 hP
    change Q=h :: (P ++ [x,13]) at hQr
    dsimp only
    change ∃ B h z, (∀ x ∈ B, x ≤ 18) ∧ 11 ≤ h ∧ h ≤ 12 ∧ 6 ≤ z ∧ z ≤ 7 ∧
      mwedgeOK 10 (localEdge 10 Q (nextSeam 10 Q)) = true ∧ nextSeam 10 Q=h :: (B ++ [z])
    rw [hQr]
    refine ⟨B,h+6,x+4,hB,by omega,by omega,by omega,by omega,?_,hn⟩
    rw [hn]
    exact he

theorem tail7_four_original_edges (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hlo : (norm 10 A 1).2=0)
    (hhi : (norm 10 (A ++ [3]).reverse 0).2=1) :
    let K := A ++ [3]
    let Q9 := tailTenOut (tailOutCore 16 7 K)
    let Q10 := oddNineOut Q9
    mwedgeOK 10 (localEdge 7 (incomingTail 16 7 K) (tailOut 16 7 K)) = true ∧
    mwedgeOK 10 (localEdge 8 (tailOut 16 7 K) Q9) = true ∧
    mwedgeOK 10 (localEdge 9 Q9 Q10) = true ∧
    mwedgeOK 10 (localEdge 10 Q10 (nextSeam 10 Q10)) = true := by
  have hK : ∀ x ∈ A ++ [3], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · have := List.mem_singleton.mp hx
      omega
  obtain ⟨B,h,z,hB,hh0,hh1,hz0,hz1,he,hshape⟩ := tail7_phase10_next_shape A hA hlo hhi
  exact ⟨phase7_tail_accepted 16 7 _ (by decide) (by decide) (by decide) hK,
    phase8_after_tail 16 7 _ (by decide) hK,
    phase9_after_adjustable_tail 7 (by decide) (by decide) _ hK,he⟩

#print axioms tail7_phase10_next_shape
#print axioms tail7_four_original_edges

end N76FlexibleCaps
