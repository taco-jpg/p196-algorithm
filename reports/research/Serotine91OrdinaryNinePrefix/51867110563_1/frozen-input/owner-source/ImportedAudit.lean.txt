import P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hstart : (let s := nextColumns q L
  let z := nextColumns s (L+1)
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0)) :
    ∀ n, i+n<L → (∀ j, i≤j → j<i+n → q j=9) →
      (let s := nextColumns q L
  let z := nextColumns s (L+1)
  q ((i+n)-1)=9 ∧ carry q (i+n)=1 ∧
  carry q (L-((i+n)-1))=0 ∧ carry q (L-(i+n))=0 ∧
  carry s (i+n)=0 ∧ carry s (L+1-(i+n))=1 ∧
  carry z (i+n)=1 ∧ carry z (L+1-(i+n))=0) ∧ (let s := nextColumns q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (q (i+n)=0 ∨ q (i+n)=1 ∨ q (i+n)=2 ∨ q (i+n)=4 ∨ q (i+n)=9) ∧
  (q (i+n)=2 → carry s (L+1-((i+n)+1))=0 ∧ carry z (L+1-((i+n)+1))=0) ∧
  (q (i+n)=4 → carry s (L+1-((i+n)+1))=1 ∧ carry z (L+1-((i+n)+1))=0) ∧
  (q (i+n)=9 → carry q (L-((i+n)+1))=0 ∧ carry s (L+1-((i+n)+1))=1 ∧
    carry z (L+1-((i+n)+1))=0 ∧ s (i+n)=9 ∧ z (i+n)=9 ∧ w (i+n)=9 ∧
    carry q ((i+n)+1)=1 ∧ carry s ((i+n)+1)=0 ∧ carry z ((i+n)+1)=1)) := by
  exact P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix.ordinary_nine_prefix_boundary q L i hq hi0 hg hs0 hz0 hsmall hstart

#print axioms P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix.ordinary_nine_prefix_boundary
