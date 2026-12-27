import P196.Direct196Nongrowth.Profiles

set_option autoImplicit false
open Direct196Nongrowth
open DecimalDigits FoldedDecimal

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0)  : nextColumns q L i =
      image (q i) (carry q i) (carry q (L - 1 - i)) := by
  exact Direct196Nongrowth.next_column_eq_image q L i hi hsym hc

#print axioms Direct196Nongrowth.next_column_eq_image

example (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0)
    (hsmall : ∀ j, j < L → nextColumns q L j ≤ 9)  : ∀ i, i < L →
      LowSource (q i) ∧
      LowGuard (q i) (carry q i) (carry q (L - 1 - i)) := by
  exact Direct196Nongrowth.small_successor_profile q L hbound hsym hc hsmall

#print axioms Direct196Nongrowth.small_successor_profile

example (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hsmall : ∀ j, j < L →
      nextColumns (nextColumns q L) L j ≤ 9)  : ∀ i, i < L →
      TwoSourceGuard (q i) (carry q i) (carry q (L - 1 - i)) ∧
      q i ≠ 3 ∧ q i ≠ 8 ∧ q i ≠ 13 ∧ q i ≠ 18 := by
  exact Direct196Nongrowth.two_nongrowth_profile q L hbound hsym hc0 hc1 hsmall

#print axioms Direct196Nongrowth.two_nongrowth_profile
