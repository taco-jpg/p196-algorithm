import P196.UniformCapLeftTailDynamics.RootThirdFinalDomain
import P196.UniformCapLeftTailDynamics.RootSixExclusion
import P196.UniformCapLeftTailDynamics.RootFifteenExclusion

/-! Conditional constructor-facing composition inside the root pair [6,2].
The same original returning family and displayed root prefix are retained.
This module supplies no root-pair theorem for arbitrary LEFT caps. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false

theorem returning_left_suffix_w62_third_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (w : Nat) (hroot : Q 0=P++[w,6,2]) :
    w=8 := by
  have hm := returning_left_suffix_w62_third_final_domain Q h P w hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with he | he | he
  · exact False.elim (returning_left_root_six_rejected Q h P
      (by simpa only [he] using hroot))
  · exact he
  · exact False.elim (returning_left_root_fifteen_excluded Q h P
      (by simpa only [he] using hroot))

theorem checked_left_suffix_w62_third_eight
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (w : Nat) (hroot : rowFn rows 0=P++[w,6,2]) :
    w=8 := by
  exact returning_left_suffix_w62_third_eight (rowFn rows)
    (returning_left_of_checked 0 rows h) P w hroot

#print axioms returning_left_suffix_w62_third_eight
#print axioms checked_left_suffix_w62_third_eight
end UniformCapLeftTailDynamics
