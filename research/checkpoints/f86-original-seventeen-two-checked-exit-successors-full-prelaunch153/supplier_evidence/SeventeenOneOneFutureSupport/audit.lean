import SeventeenOneOneFutureSupport
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneOneFutureSupport
set_option autoImplicit false
set_option Elab.async false

theorem literal_future_seventeen_one_one_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=17)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    q (i+1)=1 ∨ q (i+1)=2 ∨ q (i+1)=3 ∨ q (i+1)=6 ∨ q (i+1)=7 ∨ q (i+1)=8 ∨ q (i+1)=10 ∨ q (i+1)=11 ∨ q (i+1)=12 ∨ q (i+1)=15 ∨ q (i+1)=16 ∨ q (i+1)=17 :=
  future_seventeen_one_one_next_support q L i hq hB hg hB0 hC0 hsmall hi hqi hBl hCl

#print axioms literal_future_seventeen_one_one_next_support
