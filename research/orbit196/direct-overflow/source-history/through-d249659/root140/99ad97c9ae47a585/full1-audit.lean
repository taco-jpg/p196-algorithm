import P196.Direct196Overflow.BFiveTwelveLowFifthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization

example (t L b : Nat) (d : Nat → Nat) (room : 6≤L) (bbit : b<2)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10+5*b,12-10*b,4]) : False :=
  Direct196Overflow.BFiveTwelveLowFifthObstruction.actual_five_twelve_bad_low_fifth_impossible
    t L b d room bbit can head

#print axioms Direct196Overflow.BFiveTwelveLowFifthObstruction.actual_five_twelve_bad_low_fifth_impossible
