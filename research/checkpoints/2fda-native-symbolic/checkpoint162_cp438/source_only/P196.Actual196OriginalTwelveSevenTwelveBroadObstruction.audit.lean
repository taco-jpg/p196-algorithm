import P196.Actual196OriginalTwelveSevenTwelveBroadObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (tau W F t V W0 : Nat) (gFinal final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (time0 : t+21=tau) (h29V : 29<V)
    (hC10 : columnSum c V 10=0) (hC11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j≤21 → columnSum c V j=18)
    (hC22 : columnSum c V 22=12) (hC23 : columnSum c V 23=7)
    (hC24 : columnSum c V 24=12) (hC25 : 9≤columnSum c V 25) : False := by
  exact Actual196OriginalTwelveSevenTwelveBroadObstruction.original_twelve_seven_twelve_broad_impossible
    tau W F t V W0 gFinal final c s segment0 same time0 h29V hC10 hC11 hblock hC22 hC23 hC24 hC25

#print axioms Actual196OriginalTwelveSevenTwelveBroadObstruction.original_twelve_seven_twelve_broad_impossible
