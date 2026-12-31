import P196.Agent104P620Witness.ActualPrefix
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
/-! SOURCE_ONLY_UNCOMPILED. Local transducer counterexamples to the
unrestricted bound; neither is asserted to lie on the actual orbit. -/
example : forwardPrefix (forwardPrefix [5,9,8,9,10] 0) 0=[1,10,17,7,10] := by decide
example : ¬ (10≤7+2) := by decide
example : forwardPrefix (forwardPrefix [5,9,4,4,15] 0) 0=[1,10,17,18,0] := by decide
example : ¬ (18≤0+9) := by decide
