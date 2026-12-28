import P196.NeutralNineCap.EightBulkPhaseSevenNineEntryExclusion
import P196.NeutralNineCap.EightBulkPhaseSevenNineNonzeroRestriction
import P196.NeutralNineCap.EightBulkPhaseSevenNineComplementRestriction

/-!
SOURCE ONLY, UNCOMPILED.
This is a same-cohort composition of three exact PENDING source modules.
None of those modules is an accepted provider at this author boundary.
The common accepted base has103 logical providers, and its compatible
Heads runtime input is still pending. No new finite enumeration occurs.
The conclusion is necessary for one SAME positive304*k return. It makes
no assertion that either surviving branch is realized.
-/
namespace NeutralNineCap.EightBulkPhaseSevenNineClassification

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseSevenNineEntryExclusion
open NeutralNineCap.EightBulkPhaseSevenNineNonzeroRestriction
open NeutralNineCap.EightBulkPhaseSevenNineComplementRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingNineClassificationLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingNineClassificationSevenStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.phase_seven_cell))

private theorem actual_output_and_inlets
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hnine : cell (fullRow k R 7) 11=9) :
    cell (fullRow k R 8) 10=9 ∧
    ((lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=1 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn 12=0) ∨
     (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn 12=1)) := by
  have lowbit :=
    existingNineClassificationLowBound (fullRow k R 7)
      (existingSeamHeadEdge k R hk h 7).1 (rightFrameAt 7).lowIn 11 (by decide)
  have highbit :=
    existingSeamHeadHighBound (fullRow k R 7)
      (existingSeamHeadEdge k R hk h 7).1 (rightFrameAt 7).highIn 12
      (existingSeamHeadFrameHigh 7)
  have edge := existingNineClassificationSevenStep k R hk h 11
    (by decide) (by omega)
  change cell (fullRow k R 8) 10=
    (cell (fullRow k R 7) 11+
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11)%10+
    (cell (fullRow k R 7) 11+
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 12)%10 at edge
  have lows : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0 ∨
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=1 := by omega
  have highs : highAt (fullRow k R 7) (rightFrameAt 7).highIn 12=0 ∨
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 12=1 := by omega
  rcases lows with l0 | l1
  · rcases highs with r0 | r1
    · have output18 : cell (fullRow k R 8) 10=18 := by
        simpa only [hnine,l0,r0] using edge
      exact False.elim
        (returning_phase_seven_nine_eighteen_impossible k R hk h hw hnine output18)
    · have output9 : cell (fullRow k R 8) 10=9 := by
        simpa only [hnine,l0,r1] using edge
      exact ⟨output9,Or.inr ⟨l0,r1⟩⟩
  · rcases highs with r0 | r1
    · have output9 : cell (fullRow k R 8) 10=9 := by
        simpa only [hnine,l1,r0] using edge
      exact ⟨output9,Or.inl ⟨l1,r0⟩⟩
    · have output0 : cell (fullRow k R 8) 10=0 := by
        simpa only [hnine,l1,r1] using edge
      exact False.elim
        (returning_phase_seven_nine_zero_output_impossible k R hk h hw hnine output0)

theorem returning_phase_seven_nine_classification
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hnine : cell (fullRow k R 7) 11=9) :
    cell (fullRow k R 8) 10=9 ∧
    ((lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=1 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn 12=0 ∧
       cell (fullRow k R 7) 9=6 ∧ cell (fullRow k R 7) 10=12 ∧
       cell (fullRow k R 8) 8=14 ∧ cell (fullRow k R 8) 9=4 ∧
       9≤cell (fullRow k R 8) 11 ∧ cell (fullRow k R 8) 11≤18) ∨
     (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn 12=1 ∧
       5≤(R 0).length ∧
       cell (fullRow k R 7) 9=1 ∧ cell (fullRow k R 7) 10=6 ∧
       cell (fullRow k R 8) 8=3 ∧ cell (fullRow k R 8) 9=13 ∧
       15≤cell (fullRow k R 7) 12 ∧ cell (fullRow k R 7) 12≤18 ∧
       10≤cell (fullRow k R 8) 11 ∧ cell (fullRow k R 8) 11≤17 ∧
       cell (fullRow k R 8) 11=
         2*(cell (fullRow k R 7) 12-10)+
           highAt (fullRow k R 7) (rightFrameAt 7).highIn 13)) := by
  rcases actual_output_and_inlets k R hk h hw hnine with ⟨output9,branches⟩
  rcases branches with ⟨l1,r0⟩ | ⟨l0,r1⟩
  · rcases returning_phase_seven_nine_nonzero_low_profile k R hk h hw hnine
      (by omega) with ⟨y,m,_,first,second,_,zlow⟩
    have zbound := existingSeamHeadCellBound (fullRow k R 8)
      (existingSeamHeadEdge k R hk h 8).1 11
    exact ⟨output9,Or.inl ⟨l1,r0,y,m,first,second,zlow,zbound⟩⟩
  · rcases returning_phase_seven_nine_zero_low_one_high_profile k R hk h hw
      hnine l0 r1 with ⟨y,m,first,second,_,_⟩
    rcases returning_phase_seven_nine_complement_next_column k R hk h hw
      hnine l0 r1 with ⟨width5,xlow,xhigh,zlow,zhigh,formula⟩
    exact ⟨output9,Or.inr
      ⟨l0,r1,width5,y,m,first,second,xlow,xhigh,zlow,zhigh,formula⟩⟩

#print axioms returning_phase_seven_nine_classification
end NeutralNineCap.EightBulkPhaseSevenNineClassification
