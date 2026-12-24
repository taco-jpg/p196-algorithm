import P196.UniformCapLeftTailDynamics.RootEightFifthRefinedIntersection
import P196.UniformCapLeftTailDynamics.RootEightFifthSevenExclusion

/-! The same actual root-eight family has fifth coefficient in four values.
This only composes the accepted five-value alphabet with the separate
same-Q fifth-seven obstruction. No new finite arithmetic is introduced. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false

theorem returning_left_root_eight_fifth_four_values
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0) ∈ [1,2,4,6] := by
  have hm := returning_left_root_eight_fifth_refined_domain Q h P0 hroot
  have hn := returning_left_root_eight_fifth_ne_seven Q h P0 hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm ⊢
  omega

theorem checked_left_root_eight_fifth_four_values
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    tail4 (rowFn rows 0) ∈ [1,2,4,6] :=
  returning_left_root_eight_fifth_four_values (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_four_values
#print axioms checked_left_root_eight_fifth_four_values
end UniformCapLeftTailDynamics
