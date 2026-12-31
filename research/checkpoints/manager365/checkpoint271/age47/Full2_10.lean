import P196.Direct196Nongrowth.KFourUnitFourActualAgeCore

open Lychrel196 DecimalDigits
open Direct196Nongrowth.KFourUnitFourActualAgeCore

-- Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width; all 5 explicit outer arguments.
example
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15 := by
  exact Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width
    t K w hpal hw

#print axioms Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width

-- Additive stronger SAME-witness result; the preceding audit is literal.
example
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    47 ≤ K := by
  exact Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width47 t K w hpal hw

#print axioms Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width47
