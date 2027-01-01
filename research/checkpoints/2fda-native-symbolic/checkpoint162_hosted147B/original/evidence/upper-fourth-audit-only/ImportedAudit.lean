import P196.Actual196TwelveTwelveFifteenSevenSixIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TwelveTwelveFifteenSevenSixIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveFifteenSevenSixIncoming.actual_qone_p_incoming_history
example
    (t L b : Nat) (d : Nat → Nat) (hL : 8≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,6,1+9*b]) :
    QOnePIncomingHistory t L b d := by
  exact @Actual196TwelveTwelveFifteenSevenSixIncoming.actual_qone_p_incoming_history
    t L b d hL hb hd hp
#print axioms Actual196TwelveTwelveFifteenSevenSixIncoming.actual_qone_p_incoming_history

#check @Actual196TwelveTwelveFifteenSevenSixIncoming.actual_qone_p_incoming_history
