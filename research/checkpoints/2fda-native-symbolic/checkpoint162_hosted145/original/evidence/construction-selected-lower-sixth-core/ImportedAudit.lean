import P196.Actual196TwelveTwelveLowerFifthSixthBound

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred

#check @Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_upper
#print axioms Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_upper
#check @Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_bit_zero
#print axioms Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_bit_zero

example (t L D : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,4,D]) : D≤12 :=
  Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_upper
    t L D d hL hd hp

example (t L b n : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hb : b<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,4,6+2*b+9*n]) : n=0 :=
  Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_bit_zero
    t L b n d hL hb hn hd hp

#check @Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_upper
#check @Actual196TwelveTwelveLowerFifthSixthBound.actual_twelve_twelve_lower_fifth_sixth_bit_zero
