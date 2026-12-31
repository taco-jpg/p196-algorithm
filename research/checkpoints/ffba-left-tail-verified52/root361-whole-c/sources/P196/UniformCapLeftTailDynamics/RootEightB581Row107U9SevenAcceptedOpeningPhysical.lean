import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenAcceptedContinuationPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows

/-! Select the accepted opening row on the SAME original D7 word.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyOneFortyFiveComplete
open B581Row107U9SevenAcceptedContinuationPhysical
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenAcceptedOpeningPhysical

structure U9SevenAcceptedOpeningOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenAcceptedContinuationOriginalData Q B
  opening :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 43).tail.tail.headD 0=9 ∧
        exitCarry ((Q 43).drop 3).reverse 0=1 ∧
        (Q 44).tail.tail.headD 0=9 ∧
        exitCarry (Q 44).tail.tail.reverse 0=0 ∧
        (Q 45).tail.tail.headD 0=5

theorem closing_b581_row107_u9_seven_accepted_opening_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenAcceptedOpeningOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_accepted_continuation_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hOpening :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q := by
    intro X hThree
    have hHeads := hOld.2.2.source_heads X hThree
    have hAccepted := returning_phase43_seven_seven_opening
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2
    exact ⟨hAccepted.1.2,hAccepted.2⟩
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      opening := hOpening
      late := ?_ }⟩
  intro X hThree
  have hWord43 := (hOld.2.2.earlier.late X hThree).2.2.1
  have hThird43 : (Q 43).tail.tail.headD 0=9 :=
    congrArg (fun A : List Nat => A.tail.tail.headD 0) hWord43
  have hSelected :
      exitCarry (Q 43).tail.tail.tail.reverse 0=1 ∧
        (Q 44).tail.tail.headD 0=9 ∧
        exitCarry (Q 44).tail.tail.reverse 0=0 ∧
        (Q 45).tail.tail.headD 0=5 := by
    have hRows := (hOpening X hThree).2.1
    rcases hRows with h9|h10|h11|h14|h150|h151
    · exact ⟨h9.2.1,h9.2.2.1,h9.2.2.2.1,h9.2.2.2.2⟩
    all_goals omega
  have hCanonical : (Q 43).tail.tail.tail=(Q 43).drop 3 :=
    (congrArg (fun A : List Nat => A.tail.tail.tail) hWord43).trans
      (congrArg (fun A : List Nat => A.drop 3) hWord43).symm
  have hCarry : exitCarry ((Q 43).drop 3).reverse 0=1 := by
    simpa only [hCanonical] using hSelected.1
  exact ⟨hThird43,hCarry,hSelected.2.1,hSelected.2.2.1,hSelected.2.2.2⟩

#print axioms closing_b581_row107_u9_seven_accepted_opening_physical
end B581Row107U9SevenAcceptedOpeningPhysical
end UniformCapLeftTailDynamics
