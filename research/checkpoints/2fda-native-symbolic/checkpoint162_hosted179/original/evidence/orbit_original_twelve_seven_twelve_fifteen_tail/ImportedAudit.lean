import P196.Actual196OriginalTwelveSevenTwelveFifteenTailObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OriginalTwelveSevenTwelveFifteenTailObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 22<L)
    (h0 : q 0=10) (h16 : q 16=7) (h17 : q 17=18)
    (h18 : q 18=18) (h19 : q 19=18) (h20 : q 20=6)
    (h21 : q 21=15) (h22 : q 22=9)
    (hlow : GrowingLow (iterPairs q L 5).2 (iterPairs q L 5).1) : False := by
  exact Actual196OriginalTwelveSevenTwelveFifteenTailObstruction.four_step_final_mode_impossible
    q L ha hL h0 h16 h17 h18 h19 h20 h21 h22 hlow

example
    (tau W F t L : Nat) (g final x : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hx : Canonical (orbit 196 t) x L) (htime : t+5=tau-1) (hL : 22<L)
    (h0 : columnSum x L 0=10) (h16 : columnSum x L 16=7)
    (h17 : columnSum x L 17=18) (h18 : columnSum x L 18=18)
    (h19 : columnSum x L 19=18) (h20 : columnSum x L 20=6)
    (h21 : columnSum x L 21=15) (h22 : columnSum x L 22=9) : False := by
  exact Actual196OriginalTwelveSevenTwelveFifteenTailObstruction.original_five_step_tail_impossible
    tau W F t L g final x segment0 hx htime hL h0 h16 h17 h18 h19 h20 h21 h22

#print axioms Actual196OriginalTwelveSevenTwelveFifteenTailObstruction.four_step_final_mode_impossible
#print axioms Actual196OriginalTwelveSevenTwelveFifteenTailObstruction.original_five_step_tail_impossible

#check @Actual196OriginalTwelveSevenTwelveFifteenTailObstruction.four_step_final_mode_impossible
#check @Actual196OriginalTwelveSevenTwelveFifteenTailObstruction.original_five_step_tail_impossible
