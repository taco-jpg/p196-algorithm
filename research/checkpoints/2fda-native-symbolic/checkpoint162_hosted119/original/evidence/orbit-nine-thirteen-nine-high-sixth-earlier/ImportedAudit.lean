import P196.Actual196NineThirteenNineHighSixthEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineHighSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s])
    (old : NineThirteenNineHighBitHistory t L v s d) :
    NineThirteenNineHighSixthEarlierHistory t L v s d :=
  @Actual196NineThirteenNineHighSixthEarlier.refine_nine_thirteen_nine_high_sixth_earlier t L v s d hL hv hp old

#check @Actual196NineThirteenNineHighSixthEarlier.refine_nine_thirteen_nine_high_sixth_earlier
#print axioms Actual196NineThirteenNineHighSixthEarlier.refine_nine_thirteen_nine_high_sixth_earlier

example (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineHighSixthEarlierHistory t L v s d) :
    NineThirteenNineHighBitHistory t L v s d :=
  @Actual196NineThirteenNineHighSixthEarlier.nine_thirteen_nine_high_sixth_earlier_preserves t L v s d h

#check @Actual196NineThirteenNineHighSixthEarlier.nine_thirteen_nine_high_sixth_earlier_preserves
#print axioms Actual196NineThirteenNineHighSixthEarlier.nine_thirteen_nine_high_sixth_earlier_preserves

example (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineHighSixthEarlierHistory t L v s d :=
  @Actual196NineThirteenNineHighSixthEarlier.actual_nine_thirteen_nine_high_sixth_earlier t L v s d hL hv hs hd hp

#check @Actual196NineThirteenNineHighSixthEarlier.actual_nine_thirteen_nine_high_sixth_earlier
#print axioms Actual196NineThirteenNineHighSixthEarlier.actual_nine_thirteen_nine_high_sixth_earlier

#check @Actual196NineThirteenNineHighSixthEarlier.refine_nine_thirteen_nine_high_sixth_earlier
#check @Actual196NineThirteenNineHighSixthEarlier.nine_thirteen_nine_high_sixth_earlier_preserves
#check @Actual196NineThirteenNineHighSixthEarlier.actual_nine_thirteen_nine_high_sixth_earlier
