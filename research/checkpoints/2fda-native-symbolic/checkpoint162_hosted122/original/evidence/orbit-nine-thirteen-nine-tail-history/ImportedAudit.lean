import P196.Actual196NineThirteenNineTailHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenNineTailHistory
open Actual196NineThirteenNineTailHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v s : Nat) (d : Nat → Nat)
    (old : NineThirteenNineHighSixthEarlierHistory t L v s d) :
    NineThirteenNineTailHistory t L v s d :=
  @Actual196NineThirteenNineTailHistory.refine_nine_thirteen_nine_tail t L v s d old

#check @Actual196NineThirteenNineTailHistory.refine_nine_thirteen_nine_tail
#print axioms Actual196NineThirteenNineTailHistory.refine_nine_thirteen_nine_tail

example
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineTailHistory t L v s d) :
    NineThirteenNineHighSixthEarlierHistory t L v s d :=
  @Actual196NineThirteenNineTailHistory.nine_thirteen_nine_tail_preserves t L v s d h

#check @Actual196NineThirteenNineTailHistory.nine_thirteen_nine_tail_preserves
#print axioms Actual196NineThirteenNineTailHistory.nine_thirteen_nine_tail_preserves

example
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineTailHistory t L v s d :=
  @Actual196NineThirteenNineTailHistory.actual_nine_thirteen_nine_tail t L v s d hL hv hs hd hp

#check @Actual196NineThirteenNineTailHistory.actual_nine_thirteen_nine_tail
#print axioms Actual196NineThirteenNineTailHistory.actual_nine_thirteen_nine_tail

#check @Actual196NineThirteenNineTailHistory.refine_nine_thirteen_nine_tail
#check @Actual196NineThirteenNineTailHistory.nine_thirteen_nine_tail_preserves
#check @Actual196NineThirteenNineTailHistory.actual_nine_thirteen_nine_tail
