import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenAcceptedEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthCellPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFourthNineLateContraction
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFourthTenElevenLateContraction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixRemainingRows

/-! Attach the complementary fourth10/11 cases to the SAME original D7 orbit.
Both complete original records and the complete accepted remaining-row
producer result remain. The accepted actual target11/12 alternative
excludes fourth9 through the existing raw contraction. No new caller
guard, target classifier or lower-bound proof is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open B581Row107U9SevenAcceptedEightPhysical B581Row107U9SevenFourthCellPhysical
open B581U9SevenFourthNineLateContraction B581U9SevenFourthTenElevenLateContraction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFourthTenElevenPhysical

abbrev U9SevenAcceptedRemainingProducer (Q : Nat → List Nat) : Prop :=
  (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q

structure U9SevenFourthTenElevenOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenAcceptedEightOriginalData Q B
  fourth : U9SevenFourthCellOriginalData Q B
  remaining : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenAcceptedRemainingProducer Q
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0≠9 ∧
        (((Q 43).drop 3).headD 0=10 ∨
         ((Q 43).drop 3).headD 0=11) ∧
        ((Q 49).tail.tail.headD 0=11 ∨ (Q 49).tail.tail.headD 0=12) ∧
        SevenEightFourthTenElevenCarryCases Q

theorem closing_b581_row107_u9_seven_fourth_ten_eleven_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthTenElevenOriginalData Q B := by
  have hEight := closing_b581_row107_u9_seven_accepted_eight_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hFourth := closing_b581_row107_u9_seven_fourth_cell_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hRemaining : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenAcceptedRemainingProducer Q := by
    intro X hThree
    have hHeads := hEight.2.2.earlier.earlier.source_heads X hThree
    have hEightHead : (Q 49).tail.headD 0=8 :=
      (hEight.2.2.late X hThree).1
    exact returning_phase43_seven_eight_six_remaining_rows
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2 hEightHead
  refine ⟨hEight.1,hEight.2.1,
    { earlier := hEight.2.2
      fourth := hFourth.2.2
      remaining := hRemaining
      late := ?_ }⟩
  intro X hThree
  have hEarlier : SevenSevenEarlierTrace Q :=
    (hEight.2.2.earlier.opening X hThree).1
  have hOpening : SevenEightOpeningFacts Q :=
    (hEight.2.2.late X hThree).2.2.2.2.2
  have hThird : (Q 43).tail.tail.headD 0=9 :=
    (hEight.2.2.earlier.late X hThree).1
  have hTarget : (Q 49).tail.tail.headD 0=11 ∨
      (Q 49).tail.tail.headD 0=12 := (hRemaining X hThree).2.1
  have hNoNine : ((Q 43).drop 3).headD 0≠9 := by
    intro hNine
    have hUpper : (Q 49).tail.tail.headD 0≤9 :=
      (seven_eight_fourth_nine_later_head_upper
        Q hEarlier hOpening hThird hNine).2.2
    rcases hTarget with hEleven | hTwelve <;> omega
  have hTenEleven : ((Q 43).drop 3).headD 0=10 ∨
      ((Q 43).drop 3).headD 0=11 := by
    have hCases := (hFourth.2.2.fourth_cases X hThree).2.2
    rcases hCases with hNine | hTen | hEleven
    · exact False.elim (hNoNine hNine)
    · exact Or.inl hTen
    · exact Or.inr hEleven
  have hCases : SevenEightFourthTenElevenCarryCases Q :=
    (seven_eight_fourth_ten_eleven_late_cases
      Q hEarlier hOpening hThird hTenEleven hTarget).2.2
  exact ⟨hNoNine,hTenEleven,hTarget,hCases⟩

#print axioms closing_b581_row107_u9_seven_fourth_ten_eleven_physical
end B581Row107U9SevenFourthTenElevenPhysical
end UniformCapLeftTailDynamics
