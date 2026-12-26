import P196.Direct196Nongrowth.Q1127161716FourTailStep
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
    (hprev : q (i-1) = 4)
    (hqLow : carry q i = 0)
    (hqBackPrev : carry q (L-(i-1)) = 0)
    (hsLow : carry (nextColumns q L) i = 1)
    (hsBack : carry (nextColumns q L) (L+1-i) = 1)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1) := by
  exact P196.Direct196Nongrowth.Q1127161716FourTailStep.growth_two_nongrowths_four_tail_step q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev hsLow hsBack htLow htBack hsmall

#print axioms P196.Direct196Nongrowth.Q1127161716FourTailStep.growth_two_nongrowths_four_tail_step
