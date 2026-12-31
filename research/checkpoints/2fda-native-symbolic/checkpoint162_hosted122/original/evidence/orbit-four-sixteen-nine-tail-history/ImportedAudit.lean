import P196.Actual196FourSixteenNineTailHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196FiveSeventeenNineEightEarlier
open Actual196FourSixteenNineTailHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v : Nat) (d : Nat → Nat)
    (old : FourSixteenNineHighSixthEarlierHistory t L v d) :
    FourSixteenNineTailHistory t L v d :=
  @Actual196FourSixteenNineTailHistory.refine_four_sixteen_nine_tail t L v d old

#check @Actual196FourSixteenNineTailHistory.refine_four_sixteen_nine_tail
#print axioms Actual196FourSixteenNineTailHistory.refine_four_sixteen_nine_tail

example
    (t L v : Nat) (d : Nat → Nat)
    (h : FourSixteenNineTailHistory t L v d) :
    FourSixteenNineHighSixthEarlierHistory t L v d :=
  @Actual196FourSixteenNineTailHistory.four_sixteen_nine_tail_preserves t L v d h

#check @Actual196FourSixteenNineTailHistory.four_sixteen_nine_tail_preserves
#print axioms Actual196FourSixteenNineTailHistory.four_sixteen_nine_tail_preserves

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,9,6,17+v]) :
    FourSixteenNineTailHistory t L v d :=
  @Actual196FourSixteenNineTailHistory.actual_four_sixteen_fourteen_nine_tail t L v d hL hv hd hp

#check @Actual196FourSixteenNineTailHistory.actual_four_sixteen_fourteen_nine_tail
#print axioms Actual196FourSixteenNineTailHistory.actual_four_sixteen_fourteen_nine_tail

#check @Actual196FourSixteenNineTailHistory.refine_four_sixteen_nine_tail
#check @Actual196FourSixteenNineTailHistory.four_sixteen_nine_tail_preserves
#check @Actual196FourSixteenNineTailHistory.actual_four_sixteen_fourteen_nine_tail
