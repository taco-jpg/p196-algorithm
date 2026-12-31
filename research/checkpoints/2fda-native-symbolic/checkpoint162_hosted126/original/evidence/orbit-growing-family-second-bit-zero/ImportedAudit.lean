import P196.Actual196EighteenFourThirteenSecondBit

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196EighteenFourThirteenSecondBit

example
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 6≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[18,4+9*a,5+9*b,4,9]) :
    b=0 :=
  Actual196EighteenFourThirteenSecondBit.actual_eighteen_fourth_four_second_bit_zero
    t L a b d hL ha hb hd hp

#check @Actual196EighteenFourThirteenSecondBit.actual_eighteen_fourth_four_second_bit_zero
#print axioms Actual196EighteenFourThirteenSecondBit.actual_eighteen_fourth_four_second_bit_zero

#check @Actual196EighteenFourThirteenSecondBit.actual_eighteen_fourth_four_second_bit_zero
