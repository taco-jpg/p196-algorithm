import P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse
set_option autoImplicit false
set_option Elab.async false

example (p : Nat → Nat) (N : Nat) (hp : Admissible N p) (hZero : carry p N=0)
    (hWord : 3 ≤ nextWidth p N ∧ nextColumns p N 0=10 ∧
      nextColumns p N 1=9 ∧ nextColumns p N 2=11) :
    (3 ≤ N ∧ p 0=5 ∧ p 1=4 ∧ p 2=15) ∧
      carry p 1=0 ∧ carry p 2=0 ∧ carry p 3=1 ∧
      backCarry p N 1=0 ∧ backCarry p N 2=1 ∧ backCarry p N 3=1 :=
  raw_nongrowing_ten_nine_eleven_inverse p N hp hZero hWord

#print axioms P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse.raw_nongrowing_ten_nine_eleven_inverse
