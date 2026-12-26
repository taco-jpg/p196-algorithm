import P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen
import P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

/-! Exclude the right coefficient14 mode using the additional same-array
depth11 boundary. The coefficient9 alternatives remain explicit.
The extra low10/high11/even11/odd11 laws are genuine hypotheses; this is
not a theorem of the Tenth rules alone and asserts no physical witness. -/
namespace UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem scalar_nine_zero_high (q : Nat)
    (high : q=(9+0)/10) : q=0 := by
  omega

private theorem scalar_fourteen_high (p q : Nat) (hp : p≤1)
    (high : q=(14+p)/10) : q=1 := by
  omega

private theorem scalar_last_rows (x y a p q : Nat)
    (hp : p≤1) (hq : q≤1)
    (lowx : 1=(x+p)/10) (lowy : 1=(y+q)/10)
    (even : x=(9+1)%10+(a+0)%10)
    (odd : y=(x+p)%10+(x+1)%10) : False := by
  have hrem : a%10<10 := Nat.mod_lt _ (by decide)
  have xupper : x≤9 := by omega
  have xnine : x=9 := by omega
  have pone : p=1 := by omega
  rw [xnine,pone] at odd
  have yzero : y=0 := by omega
  omega

private theorem fourteen_mode_false {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (h810 : H 8 10=0)
    (l910 : L 9 10=1) (l1010 : L 10 10=1)
    (a910 : A 9 10=14) (a811 : A 8 11=9)
    (l811 : L 8 11=1) : False := by
  have high811 : H 8 11=(A 8 11+H 8 10)/10 :=
    extra.high11 8 (by decide)
  have h811 : H 8 11=0 :=
    scalar_nine_zero_high (H 8 11)
      (by simpa only [a811,h810] using high811)
  have high910 : H 9 10=(A 9 10+H 9 9)/10 :=
    r.high 9 (by decide) 10 (by decide) (by decide)
  have h910 : H 9 10=1 :=
    scalar_fourteen_high (H 9 9) (H 9 10)
      (r.bounds 9 (by decide) 9).2.2
      (by simpa only [a910] using high910)
  have low911 : 1=(A 9 11+L 9 11)/10 := by
    simpa only [l910] using extra.low10 9 (by decide)
  have low1011 : 1=(A 10 11+L 10 11)/10 := by
    simpa only [l1010] using extra.low10 10 (by decide)
  have even811 : A 9 11=(9+1)%10+(A 8 12+0)%10 := by
    simpa only [a811,l811,h811] using
      extra.even11 8 (by decide) (by decide)
  have odd911 : A 10 11=(A 9 11+L 9 11)%10+(A 9 11+1)%10 := by
    simpa only [h910] using extra.odd11 9 (by decide) (by decide)
  exact scalar_last_rows (A 9 11) (A 10 11) (A 8 12) (L 9 11) (L 10 11)
    (r.bounds 9 (by decide) 11).2.1
    (r.bounds 10 (by decide) 11).2.1
    low911 low1011 even811 odd911

def TwoModes (A L : Nat → Nat → Nat) : Prop :=
  L 9 10=1 ∧ L 10 10=1 ∧ A 10 10=9 ∧ A 9 10=9 ∧
  ((A 8 11=5 ∧ L 8 10=0) ∨ (A 8 11=14 ∧ L 8 10=1))

/-- The additional same-array depth11 laws exclude the coefficient14 arm.
The profile and three-mode premises refer to the identical arrays. -/
theorem right_carry_two_modes_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (profile : Query22TenthEleventhTailRefinement.Profile A L H)
    (modes : Query22TenthRightCarryOneLowTen.LowTenBoundaryModes A L) :
    TwoModes A L := by
  rcases modes with ⟨l910,l1010,a1010,choices⟩
  refine ⟨l910,l1010,a1010,?_⟩
  rcases choices with ⟨znine,sfive,ezero⟩ |
    ⟨znine,sfourteen,eone⟩ | ⟨zfourteen,bzero,snine,_eone,fone⟩
  · exact ⟨znine,Or.inl ⟨sfive,ezero⟩⟩
  · exact ⟨znine,Or.inr ⟨sfourteen,eone⟩⟩
  · have h810 : H 8 10=0 := profile.2.2.1.trans bzero
    exact False.elim
      (fourteen_mode_false r extra h810 l910 l1010 zfourteen snine fone)

/-- Actual overlapping observations give the existing profile and three-mode
premises. The separate depth11 supplier and positive right carry are retained. -/
theorem observed_right_carry_two_modes {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    TwoModes A L := by
  have profile : Query22TenthEleventhTailRefinement.Profile A L H :=
    (Query22TenthEleventhTailRefinement.observed_tenth_eleventh_tail_profile
      r values inlets).1
  have modes : Query22TenthRightCarryOneLowTen.LowTenBoundaryModes A L :=
    Query22TenthRightCarryOneLowTen.observed_right_carry_one_with_low_ten
      r values inlets one (extra.low10 8 (by decide))
  exact right_carry_two_modes_core r extra profile modes

#print axioms UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded.right_carry_two_modes_core
#print axioms UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded.observed_right_carry_two_modes
end UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded
