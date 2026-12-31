import P196.Agent104P620Witness.ActualPrefix
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

/-! SOURCE_ONLY_UNCOMPILED. Reproducible original-forward data preparation.
No #eval in this file has been run. Native status is NOT_RUN. -/
def incomingFiveRows : List (Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × List Nat) := do
  let u ← List.range 2
  let W ← List.range 19
  let X ← List.range 19
  let a ← List.range 2
  let b ← List.range 2
  let h := [5,9,4+4*u,W,X]
  let g := forwardPrefix h a
  let d := forwardPrefix g b
  if g.take 3 == [10,18,8+9*u] then
    pure (u,W,X,a,b,h,g,d)
  else []

#eval incomingFiveRows.filter (fun row => row.2.2.2.2.2.2.2.take 4 == [1,10,17,10])
