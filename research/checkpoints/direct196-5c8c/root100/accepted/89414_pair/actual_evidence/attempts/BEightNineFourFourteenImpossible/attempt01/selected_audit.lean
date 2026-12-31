import P196.Direct196Overflow.BEightNineFourFourteenImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

example :
    ∀ (t L : Nat) (d : Nat → Nat) (_hL : 5≤L)
      (_hd : Canonical (orbit 196 t) d L)
      (_hp : wordPrefix (columnSum d L) 4=[8,9,4,14]), False :=
  Direct196Overflow.BEightNineFourFourteenImpossible.actual_eight_nine_four_fourteen_impossible

#print axioms Direct196Overflow.BEightNineFourFourteenImpossible.actual_eight_nine_four_fourteen_impossible
