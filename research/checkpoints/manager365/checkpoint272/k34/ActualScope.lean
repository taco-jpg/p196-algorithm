import P196.Direct196Nongrowth.KFourUnitFourK34Physical
import P196.Direct196Nongrowth.KFourUnitFourActualAgeCore

/-! Exact scope boundary for the physical diagnostic. The two displayed
actual hypotheses already exclude its width34 supplied w. No actual196
membership or original29 counterexample is asserted. SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourK34ActualScope
open Lychrel196 DecimalDigits
open Direct196Nongrowth.KFourUnitFourK34Physical
open Direct196Nongrowth.KFourUnitFourActualAgeCore

set_option autoImplicit false
set_option Elab.async false

theorem control_not_actual_first_hit :
    ¬ (Palindrome (orbit 196 (112 + 1)) ∧
      Canonical (orbit 196 (112 - 9)) (wordDigits 1) 34) := by
  rintro ⟨hpal, hw⟩
  have h := actual_nine_before_palindrome_width47
    112 34 (wordDigits 1) hpal hw
  omega

#print axioms control_not_actual_first_hit
end Direct196Nongrowth.KFourUnitFourK34ActualScope
