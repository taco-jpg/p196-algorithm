import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Private arithmetic for the saved G47 first-live
two-flat-map obstruction. This draft is not an accepted actual-history cap. -/
namespace Direct196Overflow.G47FirstLiveDraft
set_option autoImplicit false

private theorem flat_one_forces_zero
    (x b : Nat) (bit : b≤1) (reverse : (x+b)/10=0)
    (emitted : 1=x%10+(x+b)%10) : x=0 ∧ b=1 := by
  have small : x≤9 := by omega
  omega

private theorem flat_one_zero_cannot_emit_zero
    (y c : Nat) (bit : c≤1) (reverse : (y+c)/10=0)
    (emitted : 0=(y+1)%10+(y+c)%10) : False := by
  have small : y≤9 := by omega
  by_cases last : y=9
  · subst y
    omega
  · have strict : y≤8 := by omega
    omega

end Direct196Overflow.G47FirstLiveDraft
