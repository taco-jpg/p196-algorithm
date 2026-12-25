import P196.Direct196Nongrowth.Q1127161716NineExitCenter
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
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 1) (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hsBack : carry (nextColumns q L) (L+1-i) = 1)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : ∀ k, k < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) k ≤ 9)
    (hExit : q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 4)
    (hHalf : 2*i+1 ≤ L) :
    q i = 0 ∨ 2*i+3 ≤ L := by
  exact P196.Direct196Nongrowth.Q1127161716NineExitCenter.ordinary_nine_exit_center_restriction q L i hq hi0 hi hg hs0 hz0 hprev hqLow hqBack hsLow hsBack hzLow hzBack hsmall hExit hHalf

#print axioms P196.Direct196Nongrowth.Q1127161716NineExitCenter.ordinary_nine_exit_center_restriction
