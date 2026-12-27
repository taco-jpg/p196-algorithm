import P196.UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement

/-! Retain the complete low/one seam profile and restrict its actual next
coefficient using the existing depth-eleven equations. Both possible
unit-residue splits are retained. No depth-twelve update is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0LowModeResidueProfile
open Query22ThirdObservedLapTenthRules Query22C0LowModeSeamRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def ZeroResidue (l x : Nat) : Prop :=
  l=0 ∧ (x=0 ∨ x=10)

def UnitResidue (l x : Nat) : Prop :=
  (l=0 ∧ (x=1 ∨ x=11)) ∨ (l=1 ∧ (x=0 ∨ x=10))

/-- Every row retains the coefficient, its predecessor, its low carry,
and the full pair of next-depth coefficient alternatives. -/
def ResidueRows (m s e l x : Nat) : Prop :=
  (m=14 ∧ s=7 ∧ e=0 ∧ ZeroResidue l x) ∨
  (m=15 ∧ s=7 ∧ e=1 ∧ ZeroResidue l x) ∨
  (m=16 ∧ s=8 ∧ e=0 ∧ UnitResidue l x) ∨
  (m=17 ∧ s=8 ∧ e=1 ∧ UnitResidue l x)

private theorem zero_residue_digits (l x : Nat) (bound : x≤18)
    (sum : l+x%10=0) : ZeroResidue l x := by
  unfold ZeroResidue
  have zero : l=0 := by omega
  exact ⟨zero,by omega⟩

private theorem unit_residue_digits (l x : Nat) (bound : x≤18)
    (sum : l+x%10=1) : UnitResidue l x := by
  unfold UnitResidue
  by_cases zero : l=0
  · exact Or.inl ⟨zero,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem scalar_residue_rows (m s e l x : Nat)
    (bit : e≤1) (bound : x≤18)
    (next : s=7+l+x%10) (step : m=2*s+e)
    (choice : m=14 ∨ m=15 ∨ m=16 ∨ m=17) :
    ResidueRows m s e l x := by
  unfold ResidueRows
  rcases choice with h14 | h15 | h16 | h17
  · exact Or.inl ⟨h14,by omega,by omega,
      zero_residue_digits l x bound (by omega)⟩
  · exact Or.inr (Or.inl ⟨h15,by omega,by omega,
      zero_residue_digits l x bound (by omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h16,by omega,by omega,
      unit_residue_digits l x bound (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h17,by omega,by omega,
      unit_residue_digits l x bound (by omega)⟩))

structure NineTailLowOneResidueProfile (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailLowOneProfile A L H
  rows : ResidueRows (A 14 11) (A 13 11) (L 13 11) (L 12 11) (A 12 12)
  coefficient12_next : A 12 12=0 ∨ A 12 12=1 ∨ A 12 12=10 ∨ A 12 12=11
  one_zero : L 18 8=0 →
    A 13 11=8 ∧ L 13 11=1 ∧ UnitResidue (L 12 11) (A 12 12)

/-- This uses only the original low-mode equations and the existing
coefficient/carry bounds. The complete seam attachment remains a field. -/
theorem nine_tail_low_one_residue_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (original : NineTailLowOneProfile A L H) :
    NineTailLowOneResidueProfile A L H := by
  have bit : L 13 11≤1 := (r.bounds 13 (by decide) 11).2.1
  have bound : A 12 12≤18 := (r.bounds 12 (by decide) 12).1
  have next : A 13 11=7+L 12 11+(A 12 12)%10 := by
    simpa only [original.first_bit] using original.layer.coefficient13
  have step : A 14 11=2*A 13 11+L 13 11 :=
    original.original.original.later.intersection.ports.step13
  have choice : A 14 11=14 ∨ A 14 11=15 ∨ A 14 11=16 ∨ A 14 11=17 := by
    by_cases zero : L 18 8=0
    · exact Or.inr (Or.inr (Or.inr (original.one_zero zero)))
    · have one : L 18 8=1 := by
        have bit18 : L 18 8≤1 := (r.bounds 18 (by decide) 8).2.1
        omega
      rcases original.one_one one with h16 | h14 | h15
      · exact Or.inr (Or.inr (Or.inl h16.1))
      · exact Or.inl h14.1
      · exact Or.inr (Or.inl h15.1)
  have rows := scalar_residue_rows (A 14 11) (A 13 11) (L 13 11)
    (L 12 11) (A 12 12) bit bound next step choice
  have digits : A 12 12=0 ∨ A 12 12=1 ∨ A 12 12=10 ∨ A 12 12=11 := by
    rcases rows with h14 | h15 | h16 | h17
    · rcases h14.2.2.2.2 with zero | ten
      · exact Or.inl zero
      · exact Or.inr (Or.inr (Or.inl ten))
    · rcases h15.2.2.2.2 with zero | ten
      · exact Or.inl zero
      · exact Or.inr (Or.inr (Or.inl ten))
    · rcases h16.2.2.2 with ⟨_l,one|eleven⟩ | ⟨_l,zero|ten⟩
      · exact Or.inr (Or.inl one)
      · exact Or.inr (Or.inr (Or.inr eleven))
      · exact Or.inl zero
      · exact Or.inr (Or.inr (Or.inl ten))
    · rcases h17.2.2.2 with ⟨_l,one|eleven⟩ | ⟨_l,zero|ten⟩
      · exact Or.inr (Or.inl one)
      · exact Or.inr (Or.inr (Or.inr eleven))
      · exact Or.inl zero
      · exact Or.inr (Or.inr (Or.inl ten))
  refine ⟨original,rows,digits,?_⟩
  intro zero
  have h17 : A 14 11=17 := original.one_zero zero
  exact ⟨by omega,by omega,
    unit_residue_digits (L 12 11) (A 12 12) bound (by omega)⟩

structure RetainedLowModeResidueProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedLowModeProfile A L H
  low_one : L 12 10=0 → L 18 7=1 → NineTailLowOneResidueProfile A L H

theorem retained_low_mode_residue_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (original : RetainedLowModeProfile A L H) :
    RetainedLowModeResidueProfile A L H := by
  exact ⟨original,fun zero one =>
    nine_tail_low_one_residue_profile r (original.low_one zero one)⟩

/-- Preserve the complete observed and retained profiles before appending
the conditional next-coefficient restriction on the same arrays. -/
theorem observed_low_mode_residue_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedLowModeResidueProfile A L H := by
  obtain ⟨observed,original⟩ := observed_low_mode_profile r extra values inlets
  exact ⟨observed,retained_low_mode_residue_profile r original⟩

#print axioms UniformSixRelaxationProbe.Query22C0LowModeResidueProfile.nine_tail_low_one_residue_profile
#print axioms UniformSixRelaxationProbe.Query22C0LowModeResidueProfile.retained_low_mode_residue_profile
#print axioms UniformSixRelaxationProbe.Query22C0LowModeResidueProfile.observed_low_mode_residue_profile
end UniformSixRelaxationProbe.Query22C0LowModeResidueProfile
