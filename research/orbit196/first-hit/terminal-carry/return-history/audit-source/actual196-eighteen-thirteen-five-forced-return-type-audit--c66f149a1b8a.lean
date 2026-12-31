import P196.Actual196EighteenThirteenFiveForcedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196EighteenFourThirteenGrowingRefinement
open Actual196EighteenFourFiveFourObstruction
open Actual196EighteenThirteenFiveForcedReturn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196EighteenThirteenFiveForcedReturn.refine_eighteen_thirteen_five_forced_frame
example
    (t K v : Nat) (e : Nat → Nat)
    (old : EighteenFourThirteenRefinedFrame t K v e) :
    EighteenThirteenFiveForcedFrame t K v e :=
  Actual196EighteenThirteenFiveForcedReturn.refine_eighteen_thirteen_five_forced_frame t K v e old
#print axioms Actual196EighteenThirteenFiveForcedReturn.refine_eighteen_thirteen_five_forced_frame

#check @Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_preserves
example
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenThirteenFiveForcedFrame t K v e) :
    EighteenFourThirteenRefinedFrame t K v e :=
  Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_preserves t K v e h
#print axioms Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_preserves

#check @Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_earlier
example
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenThirteenFiveForcedFrame t K v e) :
    EighteenThirteenFiveGrowingEarlierHistory t K v e :=
  Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_earlier t K v e h
#print axioms Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_earlier

#check @Actual196EighteenThirteenFiveForcedReturn.refine_eighteen_thirteen_five_forced_frame
#check @Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_preserves
#check @Actual196EighteenThirteenFiveForcedReturn.eighteen_thirteen_five_forced_earlier
