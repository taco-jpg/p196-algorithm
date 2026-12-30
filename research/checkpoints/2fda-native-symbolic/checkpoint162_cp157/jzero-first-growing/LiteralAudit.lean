import P196.Actual196C2BOneJZeroCaseOneGrowingHistory

open Lychrel196 DecimalDigits SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L v : Nat) (e : Nat → Nat)
    (_hL : 8≤L) (_hv : v<2)
    (_he : Canonical (orbit 196 t) e L)
    (_hp : wordPrefix (columnSum e L) 6=[18,13,5,4,9,16+v]),
  EighteenThirteenFiveGrowingEarlierHistory t L v e :=
  Actual196C2BOneJZeroCaseOneGrowingHistory.actual_eighteen_thirteen_five_four_nine_high_sixth_history

#check Actual196C2BOneJZeroCaseOneGrowingHistory.actual_eighteen_thirteen_five_four_nine_high_sixth_history
#print axioms Actual196C2BOneJZeroCaseOneGrowingHistory.actual_eighteen_thirteen_five_four_nine_high_sixth_history
