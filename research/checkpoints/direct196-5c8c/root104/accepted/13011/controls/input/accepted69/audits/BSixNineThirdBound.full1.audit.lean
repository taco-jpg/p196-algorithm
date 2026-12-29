import P196.Direct196Overflow.BSixNineThirdBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
set_option autoImplicit false
set_option Elab.async false
#check (Direct196Overflow.BSixNineThirdBound.actual_six_nine_third_le_thirteen :
  ∀ (t n : Nat) (d : Nat → Nat), 5 ≤ n →
    Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 2 = [6,9] → columnSum d n 2 ≤ 13)
#print axioms Direct196Overflow.BSixNineThirdBound.actual_six_nine_third_le_thirteen
