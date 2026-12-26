import P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors

/-! Exclude the positive right carry by comparing the SAME next-window
coefficient with its already derived left boundary. The eleventh Boundary
remains explicit. This forces one local carry to zero, not a P196 verdict. -/
namespace UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem scalar_zero_low (p q : Nat) (hp : p≤1)
    (low : q=(0+p)/10) : q=0 := by
  omega

private theorem scalar_ten_high (p q : Nat) (hp : p≤1)
    (high : q=(10+p)/10) : q=1 := by
  omega

private theorem shifted_first_eighth {A L H : Nat → Nat → Nat}
    (p : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d)) :
    A 13 8=4 ∨ A 13 8=9 := by
  rcases p with
    ⟨_a06,_l06,_h06,_a07,_h07,_a08,_h08,_a16,_l16,_h16,
      _a17,_l17,_h17,cases8,_rest⟩
  exact cases8

private theorem next_window_conflict {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (a128 : A 12 8=10) (a129 : A 12 9=0)
    (later : A 13 8=4 ∨ A 13 8=9) : False := by
  have low128 : L 12 8=(A 12 9+L 12 9)/10 :=
    r.low 12 (by decide) 8 (by decide) (by decide)
  have l128 : L 12 8=0 :=
    scalar_zero_low (L 12 9) (L 12 8) (r.bounds 12 (by decide) 9).2.1
      (by simpa only [a129] using low128)
  have high128 : H 12 8=(A 12 8+H 12 7)/10 :=
    r.high 12 (by decide) 8 (by decide) (by decide)
  have h128 : H 12 8=1 :=
    scalar_ten_high (H 12 7) (H 12 8) (r.bounds 12 (by decide) 7).2.2
      (by simpa only [a128] using high128)
  have a138 : A 13 8=1 := by
    simpa only [a128,l128,a129,h128] using
      r.even 12 (by decide) (by decide) 8 (by decide) (by decide)
  rcases later with four | nine
  · have impossible : (1 : Nat)=4 := a138.symm.trans four
    cases impossible
  · have impossible : (1 : Nat)=9 := a138.symm.trans nine
    cases impossible

/-- Positive right carry conflicts with the identical shifted observed window. -/
theorem observed_right_carry_one_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) : False := by
  have seam : Query22NinthOverlapSeamRigidity.OverlapSeamProfile A L :=
    Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity A L H
      r.base.current values.1 inlets.1 r.base.shifted.base values.2 inlets.2
  have a128 : A 12 8=10 := by
    rcases seam.2.2.2.2.2 with
      ⟨_a88,_a98,_l98,_a107,_l107,_a108,_a118,_l118,_l127,a128⟩
    exact a128
  have a129 : A 12 9=0 :=
    Query22C1RightEleventhSuccessors.observed_twelfth_ninth_zero
      r values inlets one extra
  have laterProfile : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d) :=
    Query22LeftBoundaryRigidity.left_boundary_profile
      (fun i d => A (i+12) d)
      (fun i d => L (i+12) d)
      (fun i d => H (i+12) d)
      r.base.shifted.base values.2 inlets.2
  exact next_window_conflict r a128 a129 (shifted_first_eighth laterProfile)

/-- The surviving observed branch has right carry zero. -/
theorem observed_right_carry_zero {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) : L 9 9=0 := by
  have bit : L 9 9≤1 := (r.bounds 9 (by decide) 9).2.1
  by_cases zero : L 9 9=0
  · exact zero
  · have one : L 9 9=1 := by omega
    exact False.elim (observed_right_carry_one_excluded r values inlets one extra)

#print axioms UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded.observed_right_carry_one_excluded
#print axioms UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded.observed_right_carry_zero
end UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded
