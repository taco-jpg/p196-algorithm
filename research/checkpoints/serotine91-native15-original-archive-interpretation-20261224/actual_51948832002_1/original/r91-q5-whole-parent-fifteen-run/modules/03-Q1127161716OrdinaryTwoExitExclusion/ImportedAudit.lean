import P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (hj0 : 1≤j) (hnext : j+1<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (j+1)≤9)
    (hports : (
  let i := j;
let s := nextColumns q L
  let z := nextColumns s (L+1)
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
))
    (hpoint : (
  let i := j;
let s := nextColumns q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
))
    (htwo : q j=2) : False := by
  exact P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion.ordinary_two_exit_impossible q L j hq hj0 hnext hg hs0 hz0 hsmall hports hpoint htwo

#print axioms P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion.ordinary_two_exit_impossible
