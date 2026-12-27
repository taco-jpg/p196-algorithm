import P196.Direct196Nongrowth.DoubleProfiles

set_option autoImplicit false
open Direct196Nongrowth
open DecimalDigits FoldedDecimal

example (q : Nat → Nat) (L : Nat)
    (hbound : ∀ j, j < L → q j ≤ 18)
    (hsym : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)  : (∀ i, i < L → nextColumns (nextColumns q L) L i ≤ 9) ↔
      ∀ i, i < L →
        DoubleLowGuard (q i)
          (carry q i + carry q (L - 1 - i))
          (carry (nextColumns q L) i +
            carry (nextColumns q L) (L - 1 - i)) := by
  exact Direct196Nongrowth.two_nongrowth_small_iff q L hbound hsym hc0 hc1

#print axioms Direct196Nongrowth.two_nongrowth_small_iff
