import P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary

/-! Three exact inner boundary modes under one additional same-witness low law.
The low10 equation is an explicit premise and is not obtained from TenthRules.
No duplicate physical supplier, selected witness, or hidden period is used. -/
namespace UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem scalar_sum_five (s e f : Nat) (hf : f≤1)
    (sum : s+e=5) (low : e=(s+f)/10) : s=5 ∧ e=0 := by
  constructor <;> omega

private theorem scalar_sum_fifteen (s e f : Nat) (hf : f≤1)
    (sum : s+e=15) (low : e=(s+f)/10) : s=14 ∧ e=1 := by
  constructor <;> omega

private theorem scalar_nine_next (f : Nat) (hf : f≤1)
    (low : 1=(9+f)/10) : f=1 := by
  omega

def LowTenBoundaryModes (A L : Nat → Nat → Nat) : Prop :=
  L 9 10=1 ∧ L 10 10=1 ∧ A 10 10=9 ∧
  ((A 9 10=9 ∧ A 8 11=5 ∧ L 8 10=0) ∨
    (A 9 10=9 ∧ A 8 11=14 ∧ L 8 10=1) ∨
    (A 9 10=14 ∧ L 8 9=0 ∧ A 8 11=9 ∧ L 8 10=1 ∧ L 8 11=1))

/-- The additional row8 low10 equation leaves three necessary boundary modes.
The first two modes retain the free next low bit. -/
theorem right_carry_one_with_low_ten {A L : Nat → Nat → Nat}
    (p : Query22TenthRightCarryOneBoundary.RightCarryOneProfile A L)
    (nextbit : L 8 11≤1)
    (low10 : L 8 10=(A 8 11+L 8 11)/10) :
    LowTenBoundaryModes A L := by
  rcases p with ⟨l910,l1010,a1010,choices⟩
  refine ⟨l910,l1010,a1010,?_⟩
  rcases choices with ⟨znine,sums⟩ | ⟨zfourteen,bzero,eone,snine⟩
  · rcases sums with sumfive | sumfifteen
    · obtain ⟨sfive,ezero⟩ :=
        scalar_sum_five (A 8 11) (L 8 10) (L 8 11)
          nextbit sumfive low10
      exact Or.inl ⟨znine,sfive,ezero⟩
    · obtain ⟨sfourteen,eone⟩ :=
        scalar_sum_fifteen (A 8 11) (L 8 10) (L 8 11)
          nextbit sumfifteen low10
      exact Or.inr (Or.inl ⟨znine,sfourteen,eone⟩)
  · have fone : L 8 11=1 :=
      scalar_nine_next (L 8 11) nextbit
        (by simpa only [eone,snine] using low10)
    exact Or.inr (Or.inr ⟨zfourteen,bzero,snine,eone,fone⟩)

/-- The observed adapter retains the genuinely additional same-array low10
premise. No field margin or physical realization is inferred here. -/
theorem observed_right_carry_one_with_low_ten
    {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1)
    (low10 : L 8 10=(A 8 11+L 8 11)/10) :
    LowTenBoundaryModes A L := by
  exact right_carry_one_with_low_ten
    (Query22TenthRightCarryOneBoundary.observed_right_carry_one_discrete_boundary
      r values inlets one)
    (r.bounds 8 (by decide) 11).2.1 low10

#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen.right_carry_one_with_low_ten
#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen.observed_right_carry_one_with_low_ten
end UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen
