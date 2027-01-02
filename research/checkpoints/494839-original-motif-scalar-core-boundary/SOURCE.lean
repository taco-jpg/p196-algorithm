import P196.OriginalMotifScalarCoreFixedCaps
import P196.OriginalMotifScalarBoundaryForward

/-!
Forward original scalar-core boundary correspondence.
This checkpoint saves the exact consecutive-edge numeric growth interface.
The complete fixed-cap/legal-edge consumer is still being composed.
No assertion of an actual returned cap cycle or196 attachment is included.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarCoreBoundary
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalArithmeticGuard (V value_stepWord)
open P196.OriginalMotifDecimalWidth
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarCoreFixedCaps
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryForward
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Consecutive full original edges identify the actual numeric step
and its growth. The next edge's overflow is the numeric growth bit. -/
theorem consecutive_motif_numeric_step
    {a b c : Frame} (e : MotifEdge a b) (v : MotifEdge b c) (k : Nat) :
    Lychrel196.step (V (a.word k)) = V (b.word (k+e.added)) ∧
    decimalLength (V (b.word (k+e.added))) =
      decimalLength (V (a.word k)) + v.overflow := by
  obtain ⟨hr, he⟩ := motif_edge_sound e k
  have ha := ready_admissible hr
  have hw : width (stepWord (a.word k)) =
      nextWidth (columns (a.word k)) (width (a.word k)) := by
    unfold stepWord
    exact width_foldPrefix (NormalizationBridge.admissible_next _ _ ha)
  have hc := admissible_value_decimalLength (width (a.word k))
    (columns (a.word k)) ha
  change decimalLength (V (a.word k)) =
    nextWidth (columns (a.word k)) (width (a.word k)) at hc
  have hwb : width (b.word (k+e.added)) =
      nextWidth (columns (a.word k)) (width (a.word k)) := by
    rw [← he, hw]
  have ht := motif_edge_value_decimalLength v (k+e.added)
  rw [hwb, ← hc] at ht
  refine ⟨?_, ht⟩
  calc
    _ = V (stepWord (a.word k)) := (value_stepWord (a.word k) hr).symm
    _ = _ := congrArg V he

end P196.OriginalMotifScalarCoreBoundary

#print axioms P196.OriginalMotifScalarCoreBoundary.consecutive_motif_numeric_step
