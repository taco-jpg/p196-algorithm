import P196.Actual196TwelveTwelveSixSixteenFifteenOneIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwelveTwelveSixSixteenFifteenOneIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveSixSixteenFifteenOneIncoming.actual_first_p_incoming_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,6,16,15,1]) :
    FirstPIncomingHistory t L d := by
  exact @Actual196TwelveTwelveSixSixteenFifteenOneIncoming.actual_first_p_incoming_history
    t L d hL hd hp
#print axioms Actual196TwelveTwelveSixSixteenFifteenOneIncoming.actual_first_p_incoming_history

#check @Actual196TwelveTwelveSixSixteenFifteenOneIncoming.actual_first_p_incoming_history
