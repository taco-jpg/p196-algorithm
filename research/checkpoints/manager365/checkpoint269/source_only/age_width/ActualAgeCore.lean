import P196.Foundations.LychrelDigitSums
import P196.Direct196Overflow.Finite110

/-! The actual first-palindrome clock excludes a width15 ancestor at t-9.
This reuses the accepted finite110 certificate and the accepted all-time
numeric width bounds. No orbit block or finite search is recomputed.
SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourActualAgeCore

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false

/-- Every canonical t-9 ancestor of an actual next palindrome has width
at least28. The supplied canonical word is retained; no inverse choice,
extra age premise, or column-profile hypothesis is used. -/
theorem actual_nine_before_palindrome_width
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15 := by
  have ht : 110 ≤ t := by
    by_cases hEarly : t + 1 ≤ 110
    · exact False.elim
        (Direct196Overflow.Finite110.no_palindrome_through_110
          (t + 1) hEarly hpal)
    · omega
  obtain ⟨v, J, hv, hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 9)
  have hJK : J = K :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 (t - 9)) v J hv).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 (t - 9)) w K hw)
  rw [hJK] at hLower hUpper
  refine ⟨ht, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms actual_nine_before_palindrome_width

end Direct196Nongrowth.KFourUnitFourActualAgeCore
