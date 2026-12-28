import P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hN : 4≤N)
    (h0 : nextColumns q N 0=10)
    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)
    (h2 : nextColumns q N 2=4)
    (h3 : nextColumns q N 3=9) :
    carry q N=0 ∧ q 0=5 ∧ carry q 1=0 ∧ carry q 2=0 ∧
      backCarry q N 1=0 ∧ backCarry q N 3=0 ∧
      ((nextColumns q N 1=6 ∧ q 1=3 ∧ q 2=2 ∧ q 3=4 ∧
        carry q 3=0 ∧ carry q 4=0 ∧
        backCarry q N 2=0 ∧ backCarry q N 4=1) ∨
       (nextColumns q N 1=15 ∧ q 1=7 ∧ q 2=12 ∧ q 3=4 ∧
        carry q 3=1 ∧ carry q 4=0 ∧
        backCarry q N 2=1 ∧ backCarry q N 4=0) ∨
       (nextColumns q N 1=15 ∧ q 1=7 ∧ q 2=12 ∧ q 3=9 ∧
        carry q 3=1 ∧ carry q 4=1 ∧
        backCarry q N 2=1 ∧ backCarry q N 4=0)) :=
  child_ten_six_or_fifteen_four_nine_predecessor q N hq hN h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor.child_ten_six_or_fifteen_four_nine_predecessor
