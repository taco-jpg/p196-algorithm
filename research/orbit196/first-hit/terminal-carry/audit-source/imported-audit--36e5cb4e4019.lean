import P196.Actual196EighteenTenEightOneThreeFifteenCuts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

example : ∀ (t L W : Nat) (d : Nat → Nat),
    7≤L → (W=5 ∨ W=12 ∨ W=13 ∨ W=14) →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 7=[18,10,8,1,3,15,W] → False :=
  Actual196EighteenTenEightOneThreeFifteenCuts.actual_eighteen_ten_eight_one_three_fifteen_impossible

#print Actual196EighteenTenEightOneThreeFifteenCuts.actual_eighteen_ten_eight_one_three_fifteen_impossible
#print axioms Actual196EighteenTenEightOneThreeFifteenCuts.actual_eighteen_ten_eight_one_three_fifteen_impossible

#check @Actual196EighteenTenEightOneThreeFifteenCuts.actual_eighteen_ten_eight_one_three_fifteen_impossible
