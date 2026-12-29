import Lean.PrivateName
import P196.NeutralNineCap.EightBulkObservedCarryBoundaryControl

/-! A source collar with the nine-cell right guard need not persist.
The full admissible row, both physical scans, the correct no-growth
clock and the prescribed zero crop are fixed. Only the proposed
next literal collar fails. No family witness or exclusion of other
shifted collar positions is asserted. -/
namespace NeutralNineCap.EightBulkSourceCollarContinuationControl

open DecimalDigits FoldedDecimal
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkObservedCarryBoundaryControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingContinuationControlRow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkObservedCarryBoundaryControl
    `NeutralNineCap.EightBulkObservedCarryBoundaryControl.row))
macro "existingContinuationControlTable" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkObservedCarryBoundaryControl
    `NeutralNineCap.EightBulkObservedCarryBoundaryControl.control_table))
macro "existingContinuationSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

private def half : List Nat :=
  List.replicate 8 6 ++ controlGap ++ List.replicate 9 12 ++ [0]

private def row (i : Nat) : Nat :=
  (half ++ half.reverse).getD i 0

/-- This is a new fixed row, with nine right-margin cells.
The already established source collar is reused through its
unchanged first23 coefficients; its prior table is not reproved. -/
private theorem row_facts :
    0<row 0 ∧
    (∀ i : Fin 50,row i.val≤18 ∧ row i.val=row (49-i.val)) ∧
    (∀ i : Fin 23,row i.val=existingContinuationControlRow false i.val) ∧
    row 23=12 ∧ row 8=13 ∧ row 40=11 ∧ carry row 8=0 := by
  decide +kernel

private theorem fixed_clock :
    (rightFrameAt 23).highLeft0.length=0 ∧
    (rightFrameAt 23).targetLeft.length=0 ∧
    lowIn 23=1 ∧ (word (next 23)).getD 0 0=8 := by
  obtain ⟨hp,hs0,hs1,hlow,hhead⟩ :
      phase 23%2=1 ∧ shift 23=3 ∧ shift (next 23)=3 ∧
      lowIn 23=1 ∧ (word (next 23)).getD 0 0=8 := by
    decide +kernel
  have hs :
      phase (next 23)%2=1-phase 23%2 ∧
      shift (next 23)=(shift 23+(tableFrame (23%76)).targetLeft.length)%8 ∧
      (tableFrame (23%76)).highLeft0.length=1-phase 23%2 ∧
      (tableFrame (23%76)).targetLeft.length<2 :=
    existingContinuationSchedule (⟨23,by decide⟩ : Fin 304)
  have hg := hs.2.2.1
  simp only [hp,Nat.sub_self] at hg
  have hcropStep := hs.2.1
  have hcropBound := hs.2.2.2
  simp only [hs0,hs1] at hcropStep
  have hc : (tableFrame (23%76)).targetLeft.length=0 := by omega
  refine ⟨?_,?_,hlow,hhead⟩
  · simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate] using hg
  · simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate] using hc

private theorem row_admissible : Admissible 50 row := by
  have ht := row_facts
  refine ⟨by decide,ht.1,?_,?_,?_⟩
  · intro i hi
    exact (ht.2.1 ⟨i,hi⟩).1
  · intro i hi
    simpa only [Nat.reduceSub] using (ht.2.1 ⟨i,hi⟩).2
  · intro i hi he
    omega

/-- A genuine finite-row counterexample to unconditional literal-collar
continuation. Selected cut8, gap7 and margins8/9 are explicit.
The global overflow agrees with the original phase23 frame and its
target crop is zero. The first actual target coefficient is7,
whereas the required phase24 collar begins with8. -/
theorem nine_right_margin_source_collar_need_not_continue :
    ∃ q : Nat→Nat,
      Admissible 50 q ∧
      (∀ i,i<8→q i=6) ∧
      (∀ i,i<7→q (8+i)=controlGap.getD i 0) ∧
      (∀ i,15≤i→i<24→q i=12) ∧
      (∀ i,i<8→q (8+i)=(word 23).getD i 0) ∧
      carry q 50=(rightFrameAt 23).highLeft0.length ∧
      (rightFrameAt 23).targetLeft.length=0 ∧
      carry q 8=0 ∧ lowIn 23=1 ∧
      nextColumns q 50 8=7 ∧ (word (next 23)).getD 0 0=8 ∧
      ¬ (∀ i,i<8→
        nextColumns q 50 (8+(rightFrameAt 23).targetLeft.length+i)=
          (word (next 23)).getD i 0) := by
  obtain ⟨_,_,hshared,h23,h8,h40,hcarry8⟩ := row_facts
  obtain ⟨hgrowth,hcrop,hlow,hhead⟩ := fixed_clock
  obtain ⟨_,_,hleftOld,hrightOld,hgapOld,hwordOld,_,_⟩ :=
    existingContinuationControlTable false
  have hleft : ∀ i,i<8→row i=6 := by
    intro i hi
    exact (hshared ⟨i,by omega⟩).trans (hleftOld ⟨i,hi⟩)
  have hgap : ∀ i,i<7→row (8+i)=controlGap.getD i 0 := by
    intro i hi
    exact (hshared ⟨8+i,by omega⟩).trans (hgapOld ⟨i,hi⟩)
  have hright : ∀ i,15≤i→i<24→row i=12 := by
    intro i hlo hhi
    by_cases he : i=23
    · simpa only [he] using h23
    · have hidx : 15+(i-15)=i := by omega
      have hh := hrightOld ⟨i-15,by omega⟩
      have hs := hshared ⟨i,by omega⟩
      rw [hidx] at hh
      exact hs.trans hh
  have hsource : ∀ i,i<8→row (8+i)=(word 23).getD i 0 := by
    intro i hi
    exact (hshared ⟨8+i,by omega⟩).trans (hwordOld ⟨i,hi⟩)
  have hoverflow : carry row 50=0 :=
    NormalizationBridge.outer_small_no_overflow row 50 row_admissible
      (by rw [hleft 0 (by decide)]; decide)
  have hcarry40 := carry_bounded row 50 row_admissible.2.2.1 40 (by decide)
  have hcarry41 : carry row 41=1 := by
    change (row 40+carry row 40)/10=1
    rw [h40]
    omega
  have houtput := FoldedDecimal.folded_emission_no_overflow
    row 50 8 (by decide) row_admissible.2.2.2.1 hoverflow
  simp only [Nat.reduceSub,h8,hcarry8,hcarry41,Nat.reduceAdd,Nat.reduceMod] at houtput
  refine ⟨row,row_admissible,hleft,hgap,hright,hsource,?_,hcrop,
    hcarry8,hlow,houtput,hhead,?_⟩
  · exact hoverflow.trans hgrowth.symm
  · intro htarget
    have hh := htarget 0 (by decide)
    simp only [hcrop,Nat.add_zero] at hh
    have hbad : (7 : Nat)=8 := houtput.symm.trans (hh.trans hhead)
    omega

#print axioms nine_right_margin_source_collar_need_not_continue

end NeutralNineCap.EightBulkSourceCollarContinuationControl
