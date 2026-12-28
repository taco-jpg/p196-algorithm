import DoubleNineSeventeenFutureSupport
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.DoubleNineSeventeenFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_future_double_nine_seventeen_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=17) (hql : carry q i=0)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    carry q (i+1)=1 ∧
    carry (nextColumns q L) (i+1)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    (q (i+1)=1 ∨ q (i+1)=6 ∨ q (i+1)=7 ∨ q (i+1)=8 ∨ q (i+1)=10 ∨
      q (i+1)=15 ∨ q (i+1)=16 ∨ q (i+1)=17 ∨ q (i+1)=18) ∧
    (nextColumns q L (i+1)=9 ∨ nextColumns q L (i+1)=14 ∨ nextColumns q L (i+1)=15 ∨
      nextColumns q L (i+1)=16 ∨ nextColumns q L (i+1)=17) :=
  future_double_nine_seventeen_next_support q L i hq hB hg hB0 hC0 hsmall hi hqi hql hBi hCi hBl hCl hBh hCh

#print axioms literal_future_double_nine_seventeen_next_support
