import P196.Direct196Overflow.AZeroMinimumWidthPalindromicCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass

set_option autoImplicit false
set_option Elab.async false

example
    (t L m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : (List.range (m + 5)).map (columnSum d L) =
      (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])))
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hwidth : L = 2 * m + 11) : False :=
  Direct196Overflow.AZeroMinimumWidthPalindromicCore.actual_A0_palindromic_boundary_impossible t L m d hcan hp hc hpal hwidth

#print axioms Direct196Overflow.AZeroMinimumWidthPalindromicCore.actual_A0_palindromic_boundary_impossible

example
    (t L m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : (List.range (m + 5)).map (columnSum d L) =
      (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])))
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hwide : 2 * m + 9 ≤ L) : 2 * m + 12 ≤ L :=
  Direct196Overflow.AZeroMinimumWidthPalindromicCore.actual_A0_palindromic_strict_width t L m d hcan hp hc hpal hwide

#print axioms Direct196Overflow.AZeroMinimumWidthPalindromicCore.actual_A0_palindromic_strict_width
