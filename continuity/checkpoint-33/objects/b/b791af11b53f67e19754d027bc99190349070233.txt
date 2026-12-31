import P196.Actual196NineThirteenNineIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196NineThirteenNineIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (K v s : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (hs : s<2) (ha : Admissible K q)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[9,13,9,9,14,6+v+9*s]) :
    s=0 ∧ NineThirteenNineGrowingFrame K v q :=
  @Actual196NineThirteenNineIncoming.nine_thirteen_nine_growing_frame K v s q hK hv hs ha hg hp

#check @Actual196NineThirteenNineIncoming.nine_thirteen_nine_growing_frame
#print axioms Actual196NineThirteenNineIncoming.nine_thirteen_nine_growing_frame

example (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineIncomingHistory t L v s d :=
  @Actual196NineThirteenNineIncoming.actual_nine_thirteen_nine_incoming_history t L v s d hL hv hs hd hp

#check @Actual196NineThirteenNineIncoming.actual_nine_thirteen_nine_incoming_history
#print axioms Actual196NineThirteenNineIncoming.actual_nine_thirteen_nine_incoming_history

#check @Actual196NineThirteenNineIncoming.nine_thirteen_nine_growing_frame
#check @Actual196NineThirteenNineIncoming.actual_nine_thirteen_nine_incoming_history
