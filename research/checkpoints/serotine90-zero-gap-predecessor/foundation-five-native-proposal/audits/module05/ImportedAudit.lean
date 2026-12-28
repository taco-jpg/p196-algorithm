import P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hN : 3≤N)
    (h0 : nextColumns q N 0=10)
    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)
    (h2 : nextColumns q N 2=4) :
    carry q N=0 :=
  child_ten_six_or_fifteen_four_nongrowth q N hq hN h0 h1 h2

#print axioms P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth.child_ten_six_or_fifteen_four_nongrowth
