import P196.Direct196Nongrowth.GrowingOneSevenFringe

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.GrowingOneSevenFringe
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2≤N)
    (hGrow : carry q N=1)
    (h0 : nextColumns q N 0=1)
    (h1 : nextColumns q N 1=7)
    (hBack2 : backCarry q N 2=0) :
    q 0=10 ∧ carry q 1=1 ∧
      ((q 1=6 ∧ carry q 2=0 ∧ backCarry q N 1=0) ∨
       (q 1=15 ∧ carry q 2=1 ∧ backCarry q N 1=1)) :=
  growing_one_seven_fringe q N hq hN hGrow h0 h1 hBack2

#print axioms P196.Direct196Nongrowth.GrowingOneSevenFringe.growing_one_seven_fringe
