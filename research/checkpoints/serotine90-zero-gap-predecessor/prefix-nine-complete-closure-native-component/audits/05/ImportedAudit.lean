import P196.Direct196Nongrowth.Actual

set_option autoImplicit false
open Direct196Nongrowth
open Direct196Nongrowth.Actual
open Lychrel196 DecimalDigits FoldedDecimal

example (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 2)))  : ∀ i, i < L →
      LowSource (columnSum d L i) ∧
      LowGuard (columnSum d L i)
        (carry (columnSum d L) i) (carry (columnSum d L) (L - 1 - i)) := by
  exact Direct196Nongrowth.Actual.two_nongrowth_palindrome_profile t L d hcan hc0 hc1 hpal

#print axioms Direct196Nongrowth.Actual.two_nongrowth_palindrome_profile

example (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)  : Palindrome (orbit 196 (t + 3)) ↔
      ∀ i, i < L → DoubleLowGuard (columnSum d L i)
        (carry (columnSum d L) i + carry (columnSum d L) (L - 1 - i))
        (carry (nextColumns (columnSum d L) L) i +
          carry (nextColumns (columnSum d L) L) (L - 1 - i)) := by
  exact Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff t L d hcan hc0 hc1 hc2

#print axioms Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff

example (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 3)))  : ∀ i, i < L →
      TwoSourceGuard (columnSum d L i)
        (carry (columnSum d L) i) (carry (columnSum d L) (L - 1 - i)) ∧
      columnSum d L i ≠ 3 ∧ columnSum d L i ≠ 8 ∧
      columnSum d L i ≠ 13 ∧ columnSum d L i ≠ 18 := by
  exact Direct196Nongrowth.Actual.three_nongrowth_palindrome_profile t L d hcan hc0 hc1 hc2 hpal

#print axioms Direct196Nongrowth.Actual.three_nongrowth_palindrome_profile

example (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hbad : ∃ i, i < L ∧
      (columnSum d L i = 3 ∨ columnSum d L i = 8 ∨
       columnSum d L i = 13 ∨ columnSum d L i = 18))  : ¬ Palindrome (orbit 196 (t + 3)) := by
  exact Direct196Nongrowth.Actual.three_nongrowth_forbidden_impossible t L d hcan hc0 hc1 hc2 hbad

#print axioms Direct196Nongrowth.Actual.three_nongrowth_forbidden_impossible
