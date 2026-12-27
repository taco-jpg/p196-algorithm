import P196.UniformSixRelaxationProbe.Query22C0LowModeNextLayer
import P196.UniformSixRelaxationProbe.Query22C0KOneNinthIntersection

/-! Logical attachment of both actual later modes to the full shifted12
Ninth intersection. Existing low-mode and k1 theorems supply all laws.
The original NineTail, mode alternatives and each complete layer result
remain attached to the SAME arrays. No scalar case is reproved. -/
namespace UniformSixRelaxationProbe.Query22C0NineTailModeIntersection
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0LowModeNextLayer Query22C0KOneNinthIntersection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def LaterModes (A L : Nat → Nat → Nat) : Prop :=
  (L 12 10=0 ∧ A 12 11=6+L 18 7) ∨
  (L 12 10=1 ∧ A 12 11=15+L 18 7)

/-- Layer objects contain their own actual mode equalities; their original
contents are retained together with the full common intersection. -/
structure BothModeNinthProfile (A L H : Nat → Nat → Nat) : Prop where
  tail : Query22C0NineTailRefinement.Refinement A L H
  modes : LaterModes A L
  intersection : LaterTailIntersection A L H
  layers : LowModeLayer A L H ∨ KOneProfile A L H

/-- Any same-array NineTail with either actual later mode reaches the same
complete Ninth intersection. Boundary remains an explicit premise. -/
theorem nine_tail_mode_intersection_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (tail : Query22C0NineTailRefinement.Refinement A L H)
    (modes : LaterModes A L) (full : ShiftedNinth A L H) :
    BothModeNinthProfile A L H := by
  have retained := modes
  rcases modes with ⟨_zero,n⟩ | ⟨one,n⟩
  · have layer := low_mode_layer_core r extra n
    have lower : 5+L 18 7≤A 13 11 :=
      Nat.le_trans
        (Nat.add_le_add_right (by decide : (5 : Nat)≤6) (L 18 7))
        layer.lower13
    have ports := later_tail_propagation_core r extra tail lower
    exact {
      tail := tail
      modes := retained
      intersection := later_tail_ninth_intersection_core r ports full
      layers := Or.inl layer }
  · have layer := k_one_ninth_intersection_core r extra tail one n full
    exact {
      tail := tail
      modes := retained
      intersection := layer.intersection
      layers := Or.inr layer }

/-- Exactly the existing second old24 observation components supply the
valid shifted12 Ninth profile. No full shifted24 observation is assumed. -/
theorem observed_nine_tail_mode_intersection {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L)
    (tail : Query22C0NineTailRefinement.Refinement A L H)
    (modes : LaterModes A L) : BothModeNinthProfile A L H := by
  have full : ShiftedNinth A L H :=
    Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
      r.base.shifted values.2 inlets.2
  exact nine_tail_mode_intersection_core r extra tail modes full

#print axioms UniformSixRelaxationProbe.Query22C0NineTailModeIntersection.nine_tail_mode_intersection_core
#print axioms UniformSixRelaxationProbe.Query22C0NineTailModeIntersection.observed_nine_tail_mode_intersection
end UniformSixRelaxationProbe.Query22C0NineTailModeIntersection
