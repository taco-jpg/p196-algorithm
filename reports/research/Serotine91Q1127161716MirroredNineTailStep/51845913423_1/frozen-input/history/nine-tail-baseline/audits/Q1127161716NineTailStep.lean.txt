import P196.Direct196Nongrowth.Q1127161716NineTailStep
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 1)
    (hqBackPrev : carry q (L-(i-1)) = 0)
    (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hsBack : carry (nextColumns q L) (L+1-i) = 1)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 4 ∨ q i = 9) ∧
    (q i = 2 → carry s (L+1-(i+1)) = 0 ∧ carry t (L+1-(i+1)) = 0) ∧
    (q i = 4 → carry s (L+1-(i+1)) = 1 ∧ carry t (L+1-(i+1)) = 0) ∧
    (q i = 9 → carry q (L-(i+1)) = 0 ∧ carry s (L+1-(i+1)) = 1 ∧
      carry t (L+1-(i+1)) = 0 ∧ s i = 9 ∧ t i = 9 ∧ r i = 9 ∧
      carry q (i+1) = 1 ∧ carry s (i+1) = 0 ∧ carry t (i+1) = 1) := by
  exact P196.Direct196Nongrowth.Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev hqBack hsLow hsBack htLow htBack hsmall

#print axioms P196.Direct196Nongrowth.Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
