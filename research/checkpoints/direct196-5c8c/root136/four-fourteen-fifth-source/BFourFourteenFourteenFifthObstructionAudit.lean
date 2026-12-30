import P196.Direct196Overflow.BFourFourteenFourteenFifthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization

#check (@Direct196Overflow.BFourFourteenFourteenFifthObstruction.actual_two_seven_seven_fifth_bound :
  ∀ (t L b v : Nat) (d : Nat → Nat), 6≤L → b<2 →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 5=[2,7,7,5+2*b,v] → v≤13+2*b)

#check (@Direct196Overflow.BFourFourteenFourteenFifthObstruction.actual_four_fourteen_fourteen_fifteen_fifteen_impossible :
  ∀ (t L : Nat) (d : Nat → Nat), 6≤L →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 5=[4,14,14,15,15] → False)

#print axioms Direct196Overflow.BFourFourteenFourteenFifthObstruction.actual_two_seven_seven_fifth_bound
#print axioms Direct196Overflow.BFourFourteenFourteenFifthObstruction.actual_four_fourteen_fourteen_fifteen_fifteen_impossible
