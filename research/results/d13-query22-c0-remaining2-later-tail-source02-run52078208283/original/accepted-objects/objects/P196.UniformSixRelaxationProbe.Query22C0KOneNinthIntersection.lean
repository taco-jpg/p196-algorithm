import P196.UniformSixRelaxationProbe.Query22C0LaterTailPropagation
import P196.UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement

/-! General k=1 later-tail intersection, applicable to any NineTail Refinement.
The x15 profile is only one preserved wrapper. Actual b=L(18,7), c=L(18,8),
L(16,9), every old shifted-Ninth branch and all old x15 correlations remain.
No extra observation beyond the existing same36 arrays is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0KOneNinthIntersection
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure KOneProfile (A L H : Nat → Nat → Nat) : Prop where
  tail : Query22C0NineTailRefinement.Refinement A L H
  inlet12 : L 12 10=1
  eleventh12 : A 12 11=15+L 18 7
  high1211 : H 12 11=1
  row12 : A 13 11=5+L 18 7+L 12 11+(A 12 12+1)%10
  intersection : LaterTailIntersection A L H

private theorem high_of_fifteen (b h v : Nat) (bitb : b≤1) (bith : h≤1)
    (eqn : v=(15+b+h)/10) : v=1 := by omega

private theorem row_twelve_form (b t q s : Nat) (bitb : b≤1) (bitt : t≤1)
    (step : s=(15+b+t)%10+(q+1)%10) :
    s=5+b+t+(q+1)%10 ∧ 5+b≤s := by
  have first : (15+b+t)%10=5+b+t := by
    clear step
    omega
  rw [first] at step
  exact ⟨step,by omega⟩

/-- No EightProfile or earlier x value is needed: any NineTail with the
actual k=1,n=15+b ports supplies the shared propagation interface. -/
theorem k_one_ninth_intersection_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (tail : Query22C0NineTailRefinement.Refinement A L H)
    (one : L 12 10=1) (n : A 12 11=15+L 18 7)
    (full : ShiftedNinth A L H) : KOneProfile A L H := by
  have high1211 : H 12 11=(A 12 11+H 12 10)/10 :=
    extra.high11 12 (by decide)
  have h1211 : H 12 11=1 :=
    high_of_fifteen (L 18 7) (H 12 10) (H 12 11)
      (r.bounds 18 (by decide) 7).2.1 (r.bounds 12 (by decide) 10).2.2
      (by simpa only [n] using high1211)
  have even1211 : A 13 11=(A 12 11+L 12 11)%10+(A 12 12+H 12 11)%10 :=
    extra.even11 12 (by decide) (by decide)
  have row := row_twelve_form (L 18 7) (L 12 11) (A 12 12) (A 13 11)
    (r.bounds 18 (by decide) 7).2.1 (r.bounds 12 (by decide) 11).2.1
    (by simpa only [n,h1211] using even1211)
  have ports := later_tail_propagation_core r extra tail row.2
  exact {
    tail := tail
    inlet12 := one
    eleventh12 := n
    high1211 := h1211
    row12 := row.1
    intersection := later_tail_ninth_intersection_core r ports full }

/-- The complete shifted12 Ninth supplier uses exactly the second existing
old24 Values/Inlets components of the same Tenth arrays. -/
theorem observed_k_one_ninth_intersection {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L)
    (tail : Query22C0NineTailRefinement.Refinement A L H)
    (one : L 12 10=1) (n : A 12 11=15+L 18 7) : KOneProfile A L H := by
  have full : ShiftedNinth A L H :=
    Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
      r.base.shifted values.2 inlets.2
  exact k_one_ninth_intersection_core r extra tail one n full

/-- The frozen x15 profile remains intact. This wrapper adds the general
k1 intersection without selecting the middle/high input or earlier residue. -/
theorem observed_fifteen_later_ninth_intersection {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L)
    (fifteen : Query22C0FifteenEleventhRefinement.FifteenProfile A L H) :
    Query22C0FifteenEleventhRefinement.FifteenProfile A L H ∧ KOneProfile A L H := by
  have tail := fifteen.2.2.1
  have later := fifteen.2.2.2.1
  exact ⟨fifteen,observed_k_one_ninth_intersection r extra values inlets
    tail later.2.2.1 later.2.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0KOneNinthIntersection.k_one_ninth_intersection_core
#print axioms UniformSixRelaxationProbe.Query22C0KOneNinthIntersection.observed_k_one_ninth_intersection
#print axioms UniformSixRelaxationProbe.Query22C0KOneNinthIntersection.observed_fifteen_later_ninth_intersection
end UniformSixRelaxationProbe.Query22C0KOneNinthIntersection
