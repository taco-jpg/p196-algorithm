import P196.Direct196Nongrowth.Future0001000ClockFamily

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (n t k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : k ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → k ≤ W i) ∧
      (∀ i : Nat, i < k → columnSum (D 6) (W 6) i ≤ 9) :=
  P196.Direct196Nongrowth.Future0001000ClockFamily.numeric_clock_family n t k d L hd hL hclock hpal

#print axioms P196.Direct196Nongrowth.Future0001000ClockFamily.numeric_clock_family
