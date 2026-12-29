import P196.NeutralNineCap.EightBulkSourceCollarContinuationControl

namespace NeutralNineCap.EightBulkAllShiftedCollarControl

open DecimalDigits FoldedDecimal
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkObservedCarryBoundaryControl
open NeutralNineCap.EightBulkSourceCollarContinuationControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingAllShiftedControlRow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSourceCollarContinuationControl
    `NeutralNineCap.EightBulkSourceCollarContinuationControl.row))
macro "existingAllShiftedControlFacts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSourceCollarContinuationControl
    `NeutralNineCap.EightBulkSourceCollarContinuationControl.row_facts))
macro "existingAllShiftedControlAdmissible" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSourceCollarContinuationControl
    `NeutralNineCap.EightBulkSourceCollarContinuationControl.row_admissible))
macro "existingAllShiftedControlClock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSourceCollarContinuationControl
    `NeutralNineCap.EightBulkSourceCollarContinuationControl.fixed_clock))

/-- This is a new finite fact about the same explicit fifty-column row.
It does not re-evaluate the accepted schedule or a sourceCheck predicate. -/
private theorem actual_target_cells_ne_eight :
    ∀ i : Fin 50,
      nextColumns existingAllShiftedControlRow 50 i.val ≠ 8 := by
  decide +kernel

/-- The same admissible row has no complete phase24 collar anywhere in its
actual successor. The actual source inlet0 and canonical inlet1 are retained
explicitly; this does not assert a canonical incoming port or an orbit of196. -/
theorem nine_right_margin_source_collar_has_no_target_placement :
    ∃ q : Nat→Nat,
      Admissible 50 q ∧
      (∀ i,i<8→q i=6) ∧
      (∀ i,i<7→q (8+i)=controlGap.getD i 0) ∧
      (∀ i,15≤i→i<24→q i=12) ∧
      (∀ i,i<8→q (8+i)=(word 23).getD i 0) ∧
      carry q 50=(rightFrameAt 23).highLeft0.length ∧
      (rightFrameAt 23).targetLeft.length=0 ∧
      carry q 8=0 ∧ lowIn 23=1 ∧
      nextWidth q 50=50 ∧
      (∀ i,i<nextWidth q 50→nextColumns q 50 i ≠ 8) ∧
      (∀ j,j+8≤nextWidth q 50→
        ¬ (∀ i,i<8→nextColumns q 50 (j+i)=(word (next 23)).getD i 0)) := by
  obtain ⟨_,_,hshared,h23,_,_,hcarry8⟩ := existingAllShiftedControlFacts
  obtain ⟨hgrowth,hcrop,hlow,hhead⟩ := existingAllShiftedControlClock
  obtain ⟨_,_,hleftOld,hrightOld,hgapOld,hwordOld,_,_⟩ :=
    existingContinuationControlTable false
  have hleft : ∀ i,i<8→existingAllShiftedControlRow i=6 := by
    intro i hi
    exact (hshared ⟨i,by omega⟩).trans (hleftOld ⟨i,hi⟩)
  have hgap : ∀ i,i<7→
      existingAllShiftedControlRow (8+i)=controlGap.getD i 0 := by
    intro i hi
    exact (hshared ⟨8+i,by omega⟩).trans (hgapOld ⟨i,hi⟩)
  have hright : ∀ i,15≤i→i<24→existingAllShiftedControlRow i=12 := by
    intro i hlo hhi
    by_cases he : i=23
    · simpa only [he] using h23
    · have hidx : 15+(i-15)=i := by omega
      have hh := hrightOld ⟨i-15,by omega⟩
      have hs := hshared ⟨i,by omega⟩
      rw [hidx] at hh
      exact hs.trans hh
  have hsource : ∀ i,i<8→
      existingAllShiftedControlRow (8+i)=(word 23).getD i 0 := by
    intro i hi
    exact (hshared ⟨8+i,by omega⟩).trans (hwordOld ⟨i,hi⟩)
  have hoverflow : carry existingAllShiftedControlRow 50=0 :=
    NormalizationBridge.outer_small_no_overflow
      existingAllShiftedControlRow 50 existingAllShiftedControlAdmissible
      (by rw [hleft 0 (by decide)]; decide)
  have hwidth : nextWidth existingAllShiftedControlRow 50=50 := by
    simp only [nextWidth,hoverflow,ite_true]
  have hnoEight : ∀ i,i<nextWidth existingAllShiftedControlRow 50→
      nextColumns existingAllShiftedControlRow 50 i ≠ 8 := by
    intro i hi
    have hi50 : i<50 := by simpa only [hwidth] using hi
    exact actual_target_cells_ne_eight ⟨i,hi50⟩
  refine ⟨existingAllShiftedControlRow,existingAllShiftedControlAdmissible,
    hleft,hgap,hright,hsource,hoverflow.trans hgrowth.symm,hcrop,
    hcarry8,hlow,hwidth,hnoEight,?_⟩
  intro j hj htarget
  have hj50 : j<nextWidth existingAllShiftedControlRow 50 := by omega
  have hh := htarget 0 (by decide)
  simp only [Nat.add_zero] at hh
  exact hnoEight j hj50 (hh.trans hhead)

#print axioms nine_right_margin_source_collar_has_no_target_placement

end NeutralNineCap.EightBulkAllShiftedCollarControl
