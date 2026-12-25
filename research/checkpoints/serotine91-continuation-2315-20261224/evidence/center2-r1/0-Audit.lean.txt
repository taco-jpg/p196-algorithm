import P196.Direct196Nongrowth.Q1127161716MirroredExitCenter
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i) (hi : i<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hprev : q (i-1)=9)
    (hqLow : carry q i=0)
    (hqBackPrev : carry q (L-(i-1))=1)
    (hsLow : carry (nextColumns q L) i=1)
    (hsBack : carry (nextColumns q L) (L+1-i)=0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i=1)
    (hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) k≤9)
    (hExit : q i=10 ∨ q i=11 ∨ q i=14)
    (hHalf : 2*i+1≤L) :
    q i=10 ∨ 2*i+3≤L := by
  exact P196.Direct196Nongrowth.Q1127161716MirroredExitCenter.mirrored_nine_exit_center_restriction q L i hq hi0 hi hg hs0 hz0 hprev hqLow hqBackPrev hsLow hsBack hzLow hzBack hsmall hExit hHalf

#print axioms P196.Direct196Nongrowth.Q1127161716MirroredExitCenter.mirrored_nine_exit_center_restriction
