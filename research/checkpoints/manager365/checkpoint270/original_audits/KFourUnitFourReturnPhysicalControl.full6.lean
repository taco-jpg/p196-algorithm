import P196.Direct196Nongrowth.KFourUnitFourReturnPhysicalControl

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalMass
open Direct196Nongrowth.KFourUnitFourReturnPhysicalControl
set_option autoImplicit false
set_option Elab.async false

example  :
    PhysicalNineStepControl 114 fixedValue fixedWidth fixedDigits := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.physical_control

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.physical_control
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.physical_control

example (t : Nat) (hOcc : OriginalRowOccurrence t)  :
    ∀ q, q < 10 → orbit 196 (t - 8 + q) = fixedValue q := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_propagates t hOcc

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_propagates
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_propagates

example (t : Nat) (hOcc : OriginalRowOccurrence t)  :
    (∀ q, q ≤ 8 → ¬ Palindrome (orbit 196 (t - 8 + q))) ∧
    Palindrome (orbit 196 (t + 1)) := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_local_first_hit t hOcc

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_local_first_hit
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_local_first_hit

example (t : Nat) (hOcc : OriginalRowOccurrence t)  :
    ∀ q, q < 10 →
      Canonical (orbit 196 (t - 8 + q)) (fixedDigits q) (fixedWidth q) := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_canonical_rows t hOcc

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_canonical_rows
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_canonical_rows

example (t : Nat) (hOcc : OriginalRowOccurrence t)  :
    (∀ a, a ≤ t → ¬ Palindrome (orbit 196 a)) ↔
      (∀ a, a < t - 8 → ¬ Palindrome (orbit 196 a)) := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_first_hit_iff t hOcc

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_first_hit_iff
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_first_hit_iff

example (t : Nat) (hOcc : OriginalRowOccurrence t)  :
    step (orbit 196 (t - 9)) = fixedValue 0 := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_requires_incoming t hOcc

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_requires_incoming
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.occurrence_requires_incoming
