import P196.Direct196Nongrowth.KFourUnitFourActualAgeCore

open Lychrel196 DecimalDigits
open Direct196Nongrowth.KFourUnitFourActualAgeCore

-- Full new five-input proposition; no added clock or width premise.
example
    (t K : Nat) (w : Nat → Nat)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hw : Canonical (orbit 196 (t - 9)) w K) :
    47 ≤ K := by
  exact Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width47 t K w hpal hw

#print axioms Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width47
