import FifteenOneLowFutureSupport
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.FifteenOneLowFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_future_fifteen_one_low_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=15) (hql : carry q i=1)
    (hBi : nextColumns q L i=14)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0) :
    carry q (i+1)=1 ∧ carry (nextColumns q L) (i+1)=1 ∧
    nextColumns (nextColumns q L) (L+1) i=9 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+1))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1 ∧
    (nextColumns q L (i+1)=14 ∨ nextColumns q L (i+1)=15) ∧
    (q (i+1)=8 ∨ q (i+1)=17 ∨ q (i+1)=18) :=
  future_fifteen_one_low_next_support q L i hq hB hg hB0 hC0 hsmall hi hqi hql hBi hBl hCl

#print axioms literal_future_fifteen_one_low_next_support
