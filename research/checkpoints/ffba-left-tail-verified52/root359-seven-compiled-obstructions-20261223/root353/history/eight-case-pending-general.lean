import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenAcceptedOpeningPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixEightClassification

/-! Reuse the existing pending six/eight classification on the SAME
original D7 orbit. The complete old producer result and opening record
are retained. The actual phase45 third cell selects the existing eight
branch; no new partition or caller guard is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenAcceptedOpeningPhysical
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeSevenEvenOpening PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenSixEightClassification
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenEightCasePhysical

structure U9SevenEightCaseOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenAcceptedOpeningOriginalData Q B
  partition :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      UniversalSevenNoNineTrace Q ∧ SevenSixEightAlternatives Q ∧
      SevenSixEightCarryRows Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.headD 0=8 ∧
        exitCarry (Q 49).tail.tail.reverse 0=1 ∧
        (Q 45).tail.tail.headD 0=5 ∧
        SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧
        SevenEightOpeningFacts Q

theorem closing_b581_row107_u9_seven_eight_case_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenEightCaseOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_accepted_opening_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hPartition :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
        (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
        SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
        FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
        FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
        SevenSevenSixtyRefined Q) ∧
        UniversalSevenNoNineTrace Q ∧ SevenSixEightAlternatives Q ∧
        SevenSixEightCarryRows Q := by
    intro X hThree
    have hHeads := hOld.2.2.earlier.source_heads X hThree
    exact returning_phase43_seven_six_eight
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      partition := hPartition
      late := ?_ }⟩
  intro X hThree
  have hFive : (Q 45).tail.tail.headD 0=5 :=
    (hOld.2.2.late X hThree).2.2.2.2
  have hClass := hPartition X hThree
  have hEight :
      (Q 49).tail.headD 0=8 ∧
        exitCarry (Q 49).tail.tail.reverse 0=1 := by
    rcases hClass.2.2.2 with hSix | hEight
    · exact False.elim ((by decide : (5 : Nat)≠7)
        (hFive.symm.trans hSix.2.2))
    · exact ⟨hEight.1,hEight.2.1⟩
  rcases hClass.2.2.1 with hSix | hEightProducer
  · exact False.elim ((by decide : (8 : Nat)≠6)
      (hEight.1.symm.trans hSix.1))
  · exact ⟨hEight.1,hEight.2,hFive,hEightProducer.2⟩

#print axioms closing_b581_row107_u9_seven_eight_case_physical
end B581Row107U9SevenEightCasePhysical
end UniformCapLeftTailDynamics
