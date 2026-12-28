import EighteenFifteenSeventeenFutureData
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.EighteenFifteenSeventeenFutureData
set_option autoImplicit false
set_option Elab.async false

theorem literal_future_eighteen_fifteen_seventeen_data
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hi : i+2<L) (hqi : q i=18) (hqn : q (i+1)=15) (hq2 : q (i+2)=17)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    nextColumns q L (i+2)=14 ∧
    (nextColumns (nextColumns q L) (L+1) (i+2)=9 ∨
      nextColumns (nextColumns q L) (L+1) (i+2)=10) ∧
    carry (nextColumns q L) (i+3)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+3)=1 :=
  future_eighteen_fifteen_seventeen_data q L i hq hB hg hB0 hi hqi hqn hq2 hBl hCl

#print axioms literal_future_eighteen_fifteen_seventeen_data
