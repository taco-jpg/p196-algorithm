import P196.UniformSixRelaxationProbe.Query22C0NineTailModeIntersection
import P196.UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement
import P196.UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile

/-! Preserved-profile C0 composition for the NineTail inputs 2/4/6/8.
Every arithmetic classification is supplied by existing theorems. The
complete original five-input profile remains in the observed result;
the disjoint (7,1)/ThreeProfile branch is passed through unchanged.
The additional Boundary is explicit. No surviving arm is asserted
realizable, and no fixed native cohort is changed by this source. -/
namespace UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile
open Query22ThirdObservedLapTenthRules Query22C0HighPairContinuation
open Query22C0NineTailModeIntersection Query22C0LaterTailPropagation
open Query22C0SixArmEleventhRefinement Query22C0FifteenEleventhRefinement
open Query22C0TenArmEleventhRefinement Query22C0BoundaryFiveInputProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def NineTailInputCases (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=2 ∧ L 9 10=0) ∨ (A 9 10=4 ∧ L 9 10=0) ∨
  (A 9 10=6 ∧ L 9 10=1) ∨ (A 9 10=8 ∧ L 9 10=1)

/-- Full prior profiles, including all earlier lifts and residues, remain
attached. Input8 retains its distinct x10 and x15 source profiles. -/
def OriginalNineTailProfile (A L H : Nat → Nat → Nat) : Prop :=
  MiddleTwoSixProfile A L H ∨ MiddleFourFifteenProfile A L H ∨
  HighSixProfile A L H ∨ HighEightTenProfile A L H ∨
  HighEightFifteenProfile A L H

structure AttachedNineTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : OriginalNineTailProfile A L H
  later : BothModeNinthProfile A L H

def SevenUnchanged (A L : Nat → Nat → Nat) : Prop :=
  A 9 10=7 ∧ L 9 10=1 ∧ Query22C0MiddlePairContinuation.ThreeProfile A L

/-- Preserve the complete existing five-input result as well as the
attached NineTail alternative or the untouched Seven/Three alternative. -/
def C0SurvivorProfile (A L H : Nat → Nat → Nat) : Prop :=
  FiveInputProfile A L ∧
    (AttachedNineTailProfile A L H ∨ SevenUnchanged A L)

private theorem six_ports_modes {A L : Nat → Nat → Nat}
    (ports : SixPortModes A L) : LaterModes A L := by
  rcases ports with ⟨k,_u,_j,n,_residue⟩ | ⟨k,_u,_j,n,_residue⟩
  · exact Or.inl ⟨k,n⟩
  · exact Or.inr ⟨k,n⟩

private theorem fifteen_ports_modes {A L : Nat → Nat → Nat}
    (ports : FifteenLaterPorts A L) : LaterModes A L :=
  Or.inr ⟨ports.2.2.1,ports.2.2.2⟩

private theorem original_tail_modes {A L H : Nat → Nat → Nat}
    (original : OriginalNineTailProfile A L H) :
    Query22C0NineTailRefinement.Refinement A L H ∧ LaterModes A L := by
  rcases original with two | four | six | ten | fifteen
  · exact ⟨two.2.2.2.2.1,six_ports_modes two.2.2.2.2.2.2.1⟩
  · have p : FifteenProfile A L H := four.2.2.2
    exact ⟨p.2.2.1,fifteen_ports_modes p.2.2.2.1⟩
  · exact ⟨six.2.2.2.2.1,six_ports_modes six.2.2.2.2.2.2⟩
  · have ports : TenTwoPorts A L := ten.2.2.2.2.2.2
    have n : A 12 11=6+L 18 7 := by
      simpa only [ports.bit18,Nat.add_zero] using ports.eleventh12
    exact ⟨ten.2.2.2.2.1,Or.inl ⟨ports.inlet12,n⟩⟩
  · have p : FifteenProfile A L H := fifteen.2.2.2.1
    exact ⟨p.2.2.1,fifteen_ports_modes p.2.2.2.1⟩

private theorem eight_coefficient_cases {A L : Nat → Nat → Nat}
    (p : EightProfile A L) : A 11 10=10 ∨ A 11 10=15 := by
  rcases p with ten | fifteen
  · exact Or.inl ten.1
  · exact Or.inr fifteen.1

private theorem selected_not_seven {A L : Nat → Nat → Nat}
    (selected : NineTailInputCases A L) : A 9 10≠7 := by
  rcases selected with two | four | six | eight
  · intro seven
    exact (by decide : (2 : Nat)≠7) (two.1.symm.trans seven)
  · intro seven
    exact (by decide : (4 : Nat)≠7) (four.1.symm.trans seven)
  · intro seven
    exact (by decide : (6 : Nat)≠7) (six.1.symm.trans seven)
  · intro seven
    exact (by decide : (8 : Nat)≠7) (eight.1.symm.trans seven)

/-- Attach the common complete Ninth intersection without discarding any
field of the exact supplied Six/Ten/Fifteen source profile. -/
theorem nine_tail_profiles_intersection_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (full : ShiftedNinth A L H) (original : OriginalNineTailProfile A L H) :
    AttachedNineTailProfile A L H := by
  obtain ⟨tail,modes⟩ := original_tail_modes original
  exact {
    original := original
    later := nine_tail_mode_intersection_core r extra tail modes full }

/-- The complete existing C0 survivor partition is retained. Inputs2/4/6/8
gain the common Ninth intersection; input7 passes through unchanged for
the separately owned ThreeTail analysis. No scalar case is reproved. -/
theorem observed_c0_survivor_ninth_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0) :
    C0SurvivorProfile A L H := by
  have original := observed_c0_five_input_profile r extra values inlets zero
  have retained := original
  have full : ShiftedNinth A L H :=
    Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
      r.base.shifted values.2 inlets.2
  rcases original with two | four | six | seven | eight
  · have p : OriginalNineTailProfile A L H :=
      Or.inl (observed_middle_two_six_refinement
        r extra values inlets zero two.1 two.2.1)
    exact ⟨retained,Or.inl (nine_tail_profiles_intersection_core r extra full p)⟩
  · have choices := eight_coefficient_cases four.2.2.1
    rcases choices with ten | fifteen
    · exact False.elim (observed_middle_four_ten_excluded
        r extra values inlets zero four.1 four.2.1 ten)
    · have p : OriginalNineTailProfile A L H :=
        Or.inr (Or.inl (observed_middle_four_fifteen_refinement
          r extra values inlets zero four.1 four.2.1 fifteen))
      exact ⟨retained,Or.inl (nine_tail_profiles_intersection_core r extra full p)⟩
  · have p : OriginalNineTailProfile A L H :=
      Or.inr (Or.inr (Or.inl (observed_high_six_refinement
        r extra values inlets zero six.1 six.2.1)))
    exact ⟨retained,Or.inl (nine_tail_profiles_intersection_core r extra full p)⟩
  · exact ⟨retained,Or.inr seven⟩
  · have choices := eight_coefficient_cases eight.2.2
    rcases choices with ten | fifteen
    · have p : OriginalNineTailProfile A L H :=
        Or.inr (Or.inr (Or.inr (Or.inl (observed_high_eight_ten_refinement
          r extra values inlets zero eight.1 eight.2.1 ten))))
      exact ⟨retained,Or.inl (nine_tail_profiles_intersection_core r extra full p)⟩
    · have p : OriginalNineTailProfile A L H :=
        Or.inr (Or.inr (Or.inr (Or.inr (observed_high_eight_fifteen_refinement
          r extra values inlets zero eight.1 eight.2.1 fifteen))))
      exact ⟨retained,Or.inl (nine_tail_profiles_intersection_core r extra full p)⟩

/-- Selecting one of the four NineTail inputs removes only the disjoint
Seven alternative. The complete original five-input profile remains. -/
theorem observed_selected_nine_tail_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (selected : NineTailInputCases A L) :
    FiveInputProfile A L ∧ AttachedNineTailProfile A L H := by
  obtain ⟨original,result⟩ :=
    observed_c0_survivor_ninth_profile r extra values inlets zero
  rcases result with attached | seven
  · exact ⟨original,attached⟩
  · exact False.elim (selected_not_seven selected seven.1)

#print axioms UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile.nine_tail_profiles_intersection_core
#print axioms UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile.observed_c0_survivor_ninth_profile
#print axioms UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile.observed_selected_nine_tail_profile
end UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile
