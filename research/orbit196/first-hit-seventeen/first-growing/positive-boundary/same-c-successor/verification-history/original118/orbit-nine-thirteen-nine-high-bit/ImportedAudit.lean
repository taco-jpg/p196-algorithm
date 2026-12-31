import P196.Actual196NineThirteenNineHighBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196FourSixteenFourteenLowFourthHighSixth
open Actual196NineThirteenNineHighBit

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s])
    (old : NineThirteenNineIncomingHistory t L v s d) :
    NineThirteenNineHighBitHistory t L v s d :=
  @Actual196NineThirteenNineHighBit.refine_nine_thirteen_nine_high_bit t L v s d hL hv hp old

#check @Actual196NineThirteenNineHighBit.refine_nine_thirteen_nine_high_bit
#print axioms Actual196NineThirteenNineHighBit.refine_nine_thirteen_nine_high_bit

example (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineHighBitHistory t L v s d) :
    NineThirteenNineIncomingHistory t L v s d :=
  @Actual196NineThirteenNineHighBit.nine_thirteen_nine_high_bit_preserves t L v s d h

#check @Actual196NineThirteenNineHighBit.nine_thirteen_nine_high_bit_preserves
#print axioms Actual196NineThirteenNineHighBit.nine_thirteen_nine_high_bit_preserves

example (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineHighBitHistory t L v s d :=
  @Actual196NineThirteenNineHighBit.actual_nine_thirteen_nine_high_bit t L v s d hL hv hs hd hp

#check @Actual196NineThirteenNineHighBit.actual_nine_thirteen_nine_high_bit
#print axioms Actual196NineThirteenNineHighBit.actual_nine_thirteen_nine_high_bit

#check @Actual196NineThirteenNineHighBit.refine_nine_thirteen_nine_high_bit
#check @Actual196NineThirteenNineHighBit.nine_thirteen_nine_high_bit_preserves
#check @Actual196NineThirteenNineHighBit.actual_nine_thirteen_nine_high_bit
