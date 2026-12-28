import DoubleSeventeenFutureFrame
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.DoubleSeventeenFutureFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_future_double_seventeen_excludes_sixteen
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=17) (hqn : q (i+1)=17)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    q (i+2)≠16 :=
  future_double_seventeen_excludes_sixteen q L i hq hB hg hB0 hC0 hsmall hi hqi hqn hBl hCl

#print axioms literal_future_double_seventeen_excludes_sixteen

theorem literal_future_double_seventeen_fifteen_frame
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=17) (hqn : q (i+1)=17) (hq2 : q (i+2)=15)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    nextColumns q L (i+2)=14 ∧
    nextColumns (nextColumns q L) (L+1) (i+2)=9 ∧
    carry (nextColumns q L) (i+3)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+3)=1 ∧
    carry (nextColumns q L) ((L+1)-(i+3))=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+3))=0 :=
  future_double_seventeen_fifteen_frame q L i hq hB hg hB0 hC0 hsmall hi hqi hqn hq2 hBl hCl

#print axioms literal_future_double_seventeen_fifteen_frame
