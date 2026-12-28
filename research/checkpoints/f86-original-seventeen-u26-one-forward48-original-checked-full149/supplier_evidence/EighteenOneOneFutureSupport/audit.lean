import EighteenOneOneFutureSupport
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.EighteenOneOneFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_future_eighteen_one_one_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=18)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    (q (i+1)≠17 ∧ q (i+1)≠18) ∧
    (q (i+1)=0 ∨ q (i+1)=1 ∨ q (i+1)=2 ∨ q (i+1)=5 ∨ q (i+1)=6 ∨ q (i+1)=7 ∨ q (i+1)=9 ∨ q (i+1)=10 ∨ q (i+1)=11 ∨ q (i+1)=14 ∨ q (i+1)=15 ∨ q (i+1)=16) :=
  future_eighteen_one_one_next_support q L i hq hB hg hB0 hC0 hsmall hi hqi hBl hCl

#print axioms literal_future_eighteen_one_one_next_support
