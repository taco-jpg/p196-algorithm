import P196.UniformCapLeftTailDynamics.RootEightFifthDomain
import P196.UniformCapLeftTailDynamics.RootEightClosingFifth

/-! Intersect the independently derived opening and true closing restrictions
on the fifth coefficient of the same actual root-eight returning cap. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false

theorem returning_left_root_eight_fifth_small_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0) ∈ [1,2,4,6,7,8] := by
  have hm := (returning_left_root_eight_fifth_domain Q h P0 hroot).1
  have hb := returning_left_root_eight_fifth_le_eight Q h P0 hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm ⊢
  omega

theorem checked_left_root_eight_fifth_small_domain
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    tail4 (rowFn rows 0) ∈ [1,2,4,6,7,8] :=
  returning_left_root_eight_fifth_small_domain (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_small_domain
#print axioms checked_left_root_eight_fifth_small_domain
end UniformCapLeftTailDynamics
