import P196.Direct196Overflow.AZeroTwoGrowthDelay
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false

example : ∀
    (r p l r' p' l' : State) (a b c : Nat)
    (_hr : Transition r a r')
    (_hp : Transition p b p') (_hl : Transition l c l')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hrg : r.overflow = 1) (_hpg : p.overflow = 1)
    (_hplow : p.low = 1) (_hphi : p.high = 1)
    (_hlhi : l.high = 1),
    9 ≤ r.delay.toNat + p.delay.toNat :=
  @Direct196Overflow.AZeroTwoGrowthDelay.high_delay_sum_lower

example : ∀
    (r p l r' p' l' : State) (a b c : Nat)
    (_hr : Transition r a r')
    (_hp : Transition p b p') (_hl : Transition l c l')
    (_hrp : emit r a r'.high = b)
    (_hpl : emit p b p'.high = c)
    (_hrg : r.overflow = 1) (_hpg : p.overflow = 1)
    (_hplow : p.low = 0) (_hphi : p.high = 0)
    (_hlhi : l.high = 0),
    r.delay.toNat + p.delay.toNat ≤ 9 :=
  @Direct196Overflow.AZeroTwoGrowthDelay.low_delay_sum_upper

example : ∀
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ n, n < 3 → Admissible (W n) (q n))
    (_hfit : ∀ n, n < 3 → j < W n)
    (_hmap : ∀ n, n < 2 → nextColumns (q n) (W n) j = q (n+1) j)
    (_hrg : carry (q 0) (W 0) = 1)
    (_hpg : carry (q 1) (W 1) = 1)
    (_hplow : carry (q 1) j = 1)
    (_hphi : carry (q 1) (W 1-j) = 1)
    (_hlhi : carry (q 2) (W 2-j) = 1),
    9 ≤ (actualState (W 0) (q 0) j).delay.toNat +
      (actualState (W 1) (q 1) j).delay.toNat :=
  @Direct196Overflow.AZeroTwoGrowthDelay.physical_high_delay_sum_lower

example : ∀
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ n, n < 3 → Admissible (W n) (q n))
    (_hfit : ∀ n, n < 3 → j < W n)
    (_hmap : ∀ n, n < 2 → nextColumns (q n) (W n) j = q (n+1) j)
    (_hrg : carry (q 0) (W 0) = 1)
    (_hpg : carry (q 1) (W 1) = 1)
    (_hplow : carry (q 1) j = 0)
    (_hphi : carry (q 1) (W 1-j) = 0)
    (_hlhi : carry (q 2) (W 2-j) = 0),
    (actualState (W 0) (q 0) j).delay.toNat +
      (actualState (W 1) (q 1) j).delay.toNat ≤ 9 :=
  @Direct196Overflow.AZeroTwoGrowthDelay.physical_low_delay_sum_upper

#print axioms Direct196Overflow.AZeroTwoGrowthDelay.high_delay_sum_lower
#print axioms Direct196Overflow.AZeroTwoGrowthDelay.low_delay_sum_upper
#print axioms Direct196Overflow.AZeroTwoGrowthDelay.physical_high_delay_sum_lower
#print axioms Direct196Overflow.AZeroTwoGrowthDelay.physical_low_delay_sum_upper
