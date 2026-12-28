import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection
import P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve

/-! Same-array M17 inputs without a selected row-twelve inlet.
The full NineTail attachment and shifted seam remain attached. The actual
row-twelve mode may be either 7 or 16. Both modes supply the same two
twelfth-depth fibres, with the next low bit left free. -/
namespace UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0SurvivorSeamIntersection Query22C0OneOneSeamProjection
open Query22C0TwelveDepthTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure SeventeenBaseProfile (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailSeamAttachment A L H
  seam : ShiftedBoundarySeam A L H
  first_bit : L 18 7=1
  selected : A 14 11=17
  second_bit : L 18 8=0
  coefficient1311 : A 13 11=8
  inlet1311 : L 13 11=1

/-- Reuse the full one-one correlation to select the opposite second bit.
The coefficient and inlet at row thirteen follow from the retained step. -/
theorem seventeen_base_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (original : NineTailSeamAttachment A L H)
    (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) (seventeen : A 14 11=17) :
    SeventeenBaseProfile A L H := by
  have second : L 18 8=0 := by
    by_cases zero : L 18 8=0
    · exact zero
    · have bit : L 18 8≤1 := (r.bounds 18 (by decide) 8).2.1
      have positive : L 18 8=1 := by omega
      have choices := nine_tail_one_one_correlations
        original.original.later.intersection full one positive
      rcases choices with branch | branch | branch | branch
      all_goals
        have fixed := branch.1
        omega
  have step := original.original.later.intersection.ports.step13
  have bit : L 13 11≤1 := (r.bounds 13 (by decide) 11).2.1
  have coefficient1311 : A 13 11=8 := by omega
  have inlet1311 : L 13 11=1 := by omega
  exact ⟨original,full,one,seventeen,second,coefficient1311,inlet1311⟩

private theorem scalar_twelfth_fibres (n g x e q h : Nat)
    (mode : n=7 ∨ n=16) (bitg : g≤1) (bite : e≤1)
    (quotient : q=n/10)
    (step : 8=(n+g)%10+(x+q)%10)
    (low : g=(x+e)/10) (high : h=(x+q)/10) :
    (g=0 ∧ x=1 ∧ h=0) ∨ (g=1 ∧ x=10 ∧ h=1) := by
  rcases mode with seven | sixteen
  · have qzero : q=0 := by simpa only [seven] using quotient
    have first : (n+g)%10=7+g := by
      rw [seven]
      exact Nat.mod_eq_of_lt (by omega)
    rw [first,qzero,Nat.add_zero] at step
    rw [qzero,Nat.add_zero] at high
    by_cases zero : g=0
    · have one : x=1 := by omega
      exact Or.inl ⟨zero,one,by omega⟩
    · have positive : g=1 := by omega
      have ten : x=10 := by omega
      exact Or.inr ⟨positive,ten,by omega⟩
  · have qone : q=1 := by simpa only [sixteen] using quotient
    have first : (n+g)%10=6+g := by rw [sixteen]; omega
    rw [first,qone] at step
    rw [qone] at high
    by_cases zero : g=0
    · have one : x=1 := by omega
      exact Or.inl ⟨zero,one,by omega⟩
    · have positive : g=1 := by omega
      have ten : x=10 := by omega
      exact Or.inr ⟨positive,ten,by omega⟩

structure SeventeenPrefixProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SeventeenBaseProfile A L H
  modes : (L 12 10=0 ∧ A 12 11=7) ∨ (L 12 10=1 ∧ A 12 11=16)
  twelfth_pair :
    (L 12 11=0 ∧ A 12 12=1 ∧ H 12 12=0) ∨
    (L 12 11=1 ∧ A 12 12=10 ∧ H 12 12=1)
  high1212 : H 12 12=L 12 11
  bound1312 : A 13 12≤11
  high1311 : H 13 11=0

/-- The high row-twelve mode is retained rather than replaced by an old
low-mode ancestor. Both twelfth fibres leave L(12,12) unselected. -/
theorem seventeen_prefix_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (original : SeventeenBaseProfile A L H) :
    SeventeenPrefixProfile A L H := by
  have modes : (L 12 10=0 ∧ A 12 11=7) ∨
      (L 12 10=1 ∧ A 12 11=16) := by
    have choices := original.original.original.later.modes
    rcases choices with ⟨zero,n⟩ | ⟨one,n⟩
    · exact Or.inl ⟨zero,by simpa only [original.first_bit] using n⟩
    · exact Or.inr ⟨one,by simpa only [original.first_bit] using n⟩
  have mode : A 12 11=7 ∨ A 12 11=16 := by
    rcases modes with low | high
    · exact Or.inl low.2
    · exact Or.inr high.2
  have bit1210 := (r.bounds 12 (by decide) 10).2.2
  have high12 : H 12 11=(A 12 11+H 12 10)/10 :=
    extra.high11 12 (by decide)
  have quotient : H 12 11=A 12 11/10 := by
    rcases mode with seven | sixteen
    · rw [seven] at high12 ⊢
      omega
    · rw [sixteen] at high12 ⊢
      omega
  have even12 : A 13 11=(A 12 11+L 12 11)%10+(A 12 12+H 12 11)%10 :=
    extra.even11 12 (by decide) (by decide)
  have low12 : L 12 11=(A 12 12+L 12 12)/10 :=
    twelfth.low10 12 (by decide)
  have high1212 : H 12 12=(A 12 12+H 12 11)/10 :=
    twelfth.high11 12 (by decide)
  have pair := scalar_twelfth_fibres (A 12 11) (L 12 11) (A 12 12)
    (L 12 12) (H 12 11) (H 12 12) mode
    (r.bounds 12 (by decide) 11).2.1
    (r.bounds 12 (by decide) 12).2.1 quotient
    (by simpa only [original.coefficient1311] using even12)
    low12 high1212
  have same : H 12 12=L 12 11 := by
    rcases pair with left | right <;> omega
  have even1212 : A 13 12=(A 12 12+L 12 12)%10+(A 12 13+H 12 12)%10 :=
    twelfth.even11 12 (by decide) (by decide)
  have bit1212 := (r.bounds 12 (by decide) 12).2.1
  have bound : A 13 12≤11 := by
    rcases pair with left | right
    · rw [left.2.1] at even1212
      omega
    · rw [right.2.1] at even1212
      omega
  have high13 : H 13 11=(A 13 11+H 13 10)/10 :=
    extra.high11 13 (by decide)
  have bit1310 := (r.bounds 13 (by decide) 10).2.2
  have h1311 : H 13 11=0 := by
    rw [original.coefficient1311] at high13
    omega
  exact ⟨original,modes,pair,same,bound,h1311⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix.seventeen_base_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix.seventeen_prefix_core
end UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix
