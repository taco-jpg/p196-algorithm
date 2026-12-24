import P196.UniformCapLeftTailDynamics.RootThirdNineExclusion
import P196.UniformCapLeftTailDynamics.RootThirdSeventeenExclusion

/-! Constructor-facing composition of the checked root-third exclusions.
This reuses the same actual returning cap and does not construct a new return. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting

set_option autoImplicit false

/-- The two accepted exclusions remove 9 and 17 from the earlier five-value
alphabet, for this actual root decomposition at rotation zero. -/
theorem returning_left_suffix_w62_third_final_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (w : Nat) (hroot : Q 0=P++[w,6,2]) :
    w∈[6,8,15] := by
  have hm := returning_left_suffix_w62_third_domain_refined Q h P w hroot
  have hn : w≠17 := by
    intro he
    exact returning_left_no_third_seventeen Q h P
      (by simpa only [he] using hroot)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm ⊢
  omega

theorem checked_left_suffix_w62_third_final_domain
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (w : Nat) (hroot : rowFn rows 0=P++[w,6,2]) :
    w∈[6,8,15] := by
  exact returning_left_suffix_w62_third_final_domain (rowFn rows)
    (returning_left_of_checked 0 rows h) P w hroot

#print axioms returning_left_suffix_w62_third_final_domain
#print axioms checked_left_suffix_w62_third_final_domain
end UniformCapLeftTailDynamics

