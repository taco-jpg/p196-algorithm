import P196.Direct196Nongrowth.DoubleGuardWholeFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap

example
    (s v w : Nat → Nat) (L : Nat)
    (hs : Admissible L s) (hv : Admissible L v)
    (hSNG : carry s L = 0) (hVNG : carry v L = 0)
    (hSV : ∀ i, i < L → nextColumns s L i = v i)
    (hVW : ∀ i, i < L → nextColumns v L i = w i)
    (hGuard : ∀ i, i < L →
      _root_.Direct196Nongrowth.DoubleLowGuard (s i)
        (carry s i + backCarry s L (i + 1))
        (carry v i + backCarry v L (i + 1))) :
    Admissible L w ∧
    (∀ i, i < L → w i ≤ 9) ∧
    (∀ i, i ≤ L → carry w i = 0) ∧
    (∀ i, i ≤ L → backCarry w L i = 0) ∧
    carry w L = 0 ∧
    (∀ i, i < L → output w i = output w (L - 1 - i)) := by
  exact P196.Direct196Nongrowth.DoubleGuardWholeFuture.double_guard_whole_future_small s v w L hs hv hSNG hVNG hSV hVW hGuard

#print axioms P196.Direct196Nongrowth.DoubleGuardWholeFuture.double_guard_whole_future_small
