import P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep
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
    (hqLow : carry q i = 0)
    (hqBackPrev : carry q (L-(i-1)) = 1)
    (hsLow : carry (nextColumns q L) i = 1)
    (hsBack : carry (nextColumns q L) (L+1-i) = 0)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    carry q (L-i)=1 ∧
    (q i=9 ∨ q i=10 ∨ q i=11 ∨ q i=14) ∧
    (s i=0 ∨ s i=1 ∨ s i=4 ∨ s i=9) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (i+1)=0 ∧
      s i=9 ∧ carry s (L+1-(i+1))=0 ∧ t i=9 ∧
      carry t (L+1-(i+1))=0 ∧ r i=9 ∧ carry s (i+1)=1 ∧ carry t (i+1)=1) ∧
    (q i=10 → carry q (i+1)=1 ∧ s i=0 ∧ carry s (i+1)=0 ∧
      t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=11 → carry q (i+1)=1 ∧ s i=1 ∧ carry s (i+1)=0 ∧
      t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=14 → carry q (i+1)=1 ∧ s i=4 ∧ carry s (i+1)=0 ∧
      carry s (L+1-(i+1))=0 ∧ t i=9 ∧ carry t (L+1-(i+1))=0 ∧
      r i=9 ∧ carry t (i+1)=1) := by
  exact P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev hsLow hsBack htLow htBack hsmall

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 0)
    (hqBackPrev : carry q (L-(i-1)) = 1)
    (hsLow : carry (nextColumns q L) i = 1)
    (hsBack : carry (nextColumns q L) (L+1-i) = 0)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    ∃ j, i≤j ∧ j<L ∧ (q j=10 ∨ q j=11 ∨ q j=14) ∧
      q (j-1)=9 ∧ carry q j=0 ∧ carry q (L-(j-1))=1 ∧
      carry s j=1 ∧ carry s (L+1-j)=0 ∧
      carry t j=1 ∧ carry t (L+1-j)=0 ∧
      (∀ k, i≤k → k<j → q k=9) := by
  exact P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep.mirrored_nine_run_has_first_exit q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev hsLow hsBack htLow htBack hsmall

#print axioms P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
#print axioms P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep.mirrored_nine_run_has_first_exit
