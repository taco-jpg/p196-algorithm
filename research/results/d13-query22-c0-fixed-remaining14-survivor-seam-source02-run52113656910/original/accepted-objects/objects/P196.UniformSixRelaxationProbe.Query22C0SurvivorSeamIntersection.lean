import P196.UniformSixRelaxationProbe.Query22C0CompleteSurvivorNinthProfile
import P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection

/-! Strengthen the retained C0 aggregate with the EXISTING full shifted12
Ninth seam intersection. This keeps all original profiles, all OneOne
branches and actual correlated ports. The small arithmetic helpers below
only intersect already-proved equalities; no recurrence, support search,
scalar boundary classification or hidden periodicity is reproved. -/
namespace UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0NineTailSurvivorProfile Query22C0CompleteSurvivorNinthProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def ShiftedBoundarySeam (A L H : Nat → Nat → Nat) : Prop :=
  Query22NinthDepthSeamIntersection.BoundarySeamProfile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)

def ShiftedZeroOneCases (A L : Nat → Nat → Nat) : Prop :=
  Query22NinthDepthSeamIntersection.ZeroOneCases
    (fun i d => A (i+12) d) (fun i d => L (i+12) d)

def ShiftedOneZeroCases (A L : Nat → Nat → Nat) : Prop :=
  Query22NinthDepthSeamIntersection.OneZeroCases
    (fun i d => A (i+12) d) (fun i d => L (i+12) d)

def OneZeroCoefficient (A : Nat → Nat → Nat) : Prop :=
  A 14 11=12 ∨ A 14 11=13 ∨ A 14 11=17

private theorem zero_one_cases {A L H : Nat → Nat → Nat}
    (full : ShiftedBoundarySeam A L H) (zero : L 18 7=0) :
    L 18 8=1 ∧ ShiftedZeroOneCases A L := by
  rcases full.2.2 with branch | branch | branch
  · exact ⟨branch.2.1,branch.2.2.1⟩
  · exact False.elim ((by decide : (0 : Nat)≠1) (zero.symm.trans branch.1))
  · exact False.elim ((by decide : (0 : Nat)≠1) (zero.symm.trans branch.1))

private theorem one_zero_cases {A L H : Nat → Nat → Nat}
    (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) (zero : L 18 8=0) :
    ShiftedOneZeroCases A L := by
  rcases full.2.2 with branch | branch | branch
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans branch.1))
  · exact branch.2.2.1
  · exact False.elim ((by decide : (0 : Nat)≠1) (zero.symm.trans branch.2.1))

private theorem nonzero_pair {A L H : Nat → Nat → Nat}
    (full : ShiftedBoundarySeam A L H) :
    ¬ (L 18 7=0 ∧ L 18 8=0) := by
  intro both
  have one := (zero_one_cases full both.1).1
  exact (by decide : (0 : Nat)≠1) (both.2.symm.trans one)

private theorem one_zero_next {A L : Nat → Nat → Nat}
    (profile : ShiftedOneZeroCases A L) :
    A 17 9=10 ∨ A 17 9=11 := by
  rcases profile with ten | eleven | eleven
  · exact Or.inl ten.1
  · exact Or.inr eleven.1
  · exact Or.inr eleven.1

private theorem six_equalities (e f q m : Nat)
    (bit : f≤1) (next : q=10 ∨ q=11)
    (eqn : q=9+2*e+f) (step : m=12+e) :
    m=12 ∨ m=13 := by
  rcases next with next | next <;> omega

private theorem eight_equalities (e f q m : Nat)
    (bit : f≤1) (next : q=10 ∨ q=11)
    (eqn : q=8+2*e+f) (step : m=16+e) :
    m=17 := by
  rcases next with next | next <;> omega

/-- A logical intersection of the existing common and full seam profiles
removes only their incompatible one-zero alternatives. All original
profiles and correlated q/g cases are retained by the outer attachment. -/
theorem nine_tail_one_zero_coefficient {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (later : LaterTailIntersection A L H)
    (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) (zero : L 18 8=0) :
    OneZeroCoefficient A := by
  have next := one_zero_next (one_zero_cases full one zero)
  have bit : L 15 10≤1 := (r.bounds 15 (by decide) 10).2.1
  have step := later.ports.step13
  rcases later.modes with branch | branch | branch | branch
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans branch.1))
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans branch.1))
  · rcases branch.2.2 with six | seven | eight | nine
    · have result := six_equalities
        (L 13 11) (L 15 10) (A 17 9) (A 14 11)
        bit next six.2.2 (by simpa only [six.1] using step)
      rcases result with twelve | thirteen
      · exact Or.inl twelve
      · exact Or.inr (Or.inl thirteen)
    · have impossible : A 17 9=14 := seven.2.2.2.2
      rcases next with ten | eleven
      · exact False.elim ((by decide : (10 : Nat)≠14) (ten.symm.trans impossible))
      · exact False.elim ((by decide : (11 : Nat)≠14) (eleven.symm.trans impossible))
    · have result := eight_equalities
        (L 13 11) (L 15 10) (A 17 9) (A 14 11)
        bit next eight.2.2.2 (by simpa only [eight.1] using step)
      exact Or.inr (Or.inr result)
    · have impossible : A 17 9=12 := nine.2.2.2.2
      rcases next with ten | eleven
      · exact False.elim ((by decide : (10 : Nat)≠12) (ten.symm.trans impossible))
      · exact False.elim ((by decide : (11 : Nat)≠12) (eleven.symm.trans impossible))
  · exact False.elim ((by decide : (0 : Nat)≠1) (zero.symm.trans branch.2.1))

def SevenCoefficient (A : Nat → Nat → Nat) : Prop :=
  A 14 11=4 ∨ A 14 11=5 ∨ A 14 11=9 ∨ A 14 11=13 ∨ A 14 11=14

private theorem seven_one_coefficient {A L H : Nat → Nat → Nat}
    (later : Query22C0SevenLaterNinthRefinement.SevenLaterIntersection A L H)
    (one : L 18 8=1) : SevenCoefficient A := by
  rcases later.modes with ⟨zero,_old⟩ | ⟨_one,modes⟩
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans zero))
  · rcases modes with four | five | nine
    · rcases four.1 with four | thirteen
      · exact Or.inl four
      · exact Or.inr (Or.inr (Or.inr (Or.inl thirteen)))
    · rcases five.1 with five | fourteen
      · exact Or.inr (Or.inl five)
      · exact Or.inr (Or.inr (Or.inr (Or.inr fourteen)))
    · exact Or.inr (Or.inr (Or.inl nine.1))

structure NineTailSeamAttachment (A L H : Nat → Nat → Nat) : Prop where
  original : AttachedNineTailProfile A L H
  one_zero_coefficient : L 18 7=1 → L 18 8=0 → OneZeroCoefficient A

structure SevenSeamAttachment (A L H : Nat → Nat → Nat) : Prop where
  original : Query22C0SevenEleventhRefinement.SelectedSevenEleventhProfile A L
  later : Query22C0SevenLaterNinthRefinement.SevenLaterIntersection A L H
  second_bit : L 18 8=1
  correlated : ShiftedZeroOneCases A L
  coefficient14 : SevenCoefficient A

structure SurvivorSeamProfile (A L H : Nat → Nat → Nat) : Prop where
  original : CompleteSurvivorProfile A L H
  seam : ShiftedBoundarySeam A L H
  nonzero : ¬ (L 18 7=0 ∧ L 18 8=0)
  branches : NineTailSeamAttachment A L H ∨ SevenSeamAttachment A L H

/-- This core consumes existing complete profiles only. In particular it
does not rebuild the original Ninth scalar classification or discard its
OneOneCases, exceptional coefficients, carry correlations or old lifts. -/
theorem c0_survivor_seam_profile_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (original : CompleteSurvivorProfile A L H)
    (full : ShiftedBoundarySeam A L H) : SurvivorSeamProfile A L H := by
  refine {
    original := original
    seam := full
    nonzero := nonzero_pair full
    branches := ?_ }
  rcases original.2 with nine | ⟨seven,later⟩
  · exact Or.inl {
      original := nine
      one_zero_coefficient := fun one zero =>
        nine_tail_one_zero_coefficient r nine.later.intersection full one zero }
  · have first : L 18 7=0 := later.original.2.2.2.2.2.1
    obtain ⟨second,correlated⟩ := zero_one_cases full first
    exact Or.inr {
      original := seven
      later := later
      second_bit := second
      correlated := correlated
      coefficient14 := seven_one_coefficient later second }

/-- Actual SAME-array observations supply the stronger shifted12 seam.
Boundary remains explicit in this observed attachment. No complete
shift24 observation, hidden period or converse is assumed. -/
theorem observed_c0_survivor_seam_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0) :
    SurvivorSeamProfile A L H := by
  have original :=
    observed_c0_complete_survivor_ninth_profile r extra values inlets zero
  have full : ShiftedBoundarySeam A L H :=
    Query22NinthDepthSeamIntersection.ninth_boundary_seam_profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
      r.base.shifted values.2 inlets.2
  exact c0_survivor_seam_profile_core r original full

#print axioms UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection.nine_tail_one_zero_coefficient
#print axioms UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection.c0_survivor_seam_profile_core
#print axioms UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection.observed_c0_survivor_seam_profile
end UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection
