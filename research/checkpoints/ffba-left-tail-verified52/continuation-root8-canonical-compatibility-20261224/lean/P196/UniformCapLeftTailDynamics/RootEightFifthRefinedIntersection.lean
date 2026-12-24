import P196.UniformCapLeftTailDynamics.RootEightFifthIntersection
import P196.UniformCapLeftTailDynamics.RootEightClosingFifthRefined

/-! Intersect the accepted opening alphabet with the actual closing
fifth bound, keeping the same returning cap throughout. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false

theorem returning_left_root_eight_fifth_refined_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0) ∈ [1,2,4,6,7] := by
  have hm := returning_left_root_eight_fifth_small_domain Q h P0 hroot
  have hb := returning_left_root_eight_fifth_le_seven Q h P0 hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm ⊢
  omega

theorem checked_left_root_eight_fifth_refined_domain
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    tail4 (rowFn rows 0) ∈ [1,2,4,6,7] :=
  returning_left_root_eight_fifth_refined_domain (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_refined_domain
#print axioms checked_left_root_eight_fifth_refined_domain
end UniformCapLeftTailDynamics
