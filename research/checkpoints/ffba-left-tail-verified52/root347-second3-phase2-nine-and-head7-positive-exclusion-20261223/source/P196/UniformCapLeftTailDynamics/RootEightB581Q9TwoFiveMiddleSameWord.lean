import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveMiddleCoupling
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFivePhaseEightSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveSmallHeadSameWord

/-! The middle earlier-phase8 branch on the SAME closing Q/B/n.
The explicit guard is on Q7.drop1++[4], never on Q7 itself.
Every original row107 guard, carry correlation, and residual map remains.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open B581Row107Q11SurvivorNext B581Q9TwoFiveCut B581Q9TwoFiveSameWord
open B581Q9TwoFivePhaseEight B581Q9TwoFivePhaseEightSameWord
open B581Q9TwoFiveSmallHeadSameWord B581Q9TwoFiveMiddleCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveMiddleSameWord

theorem closing_b581_row107_two_five_middle_three
    (Q : Nat → List Nat) (B U : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix)
    (hTailThree : (Q 11).drop 10=3::U)
    (hQ7Middle : ((Q 7).drop 1++[4]).take 10=[11,10,7,8,8,1,2,5,5,6]) :
    ClosingOpeningWholeState Q B n ∧ B581Q9TwoFiveData Q B ∧
      ∃ U7 F E D, Q 7=8::U7 ∧
        U7++[4]=[11,10,7,8,8,1,2,5,5,6]++(13::F) ∧
        (Q 9).drop 10=10::15::E ∧ U=4::D ∧
        TwoFiveThreeSurvivingHeadCase
          4 (exitCarry D.reverse 1) (((Q 13).drop 10).tail.headD 0) ∧
        Terminal16State (F++[10]) 9 ∧
        Terminal16State (E++[16,16]) 9 ∧
        AlignedPaddedState F ((15::E)++[16]) 1 0 0 6 8 0 ∧
        AlignedPaddedState E (D++[10]) 1 1 1 3 4 1 ∧
        paddedScan (aligned F 1 0) 0 0
          (6+exitCarry (aligned F 1 0).reverse 0) 8=(15::E)++[16] := by
  obtain ⟨hKeep,hData,V,x,D,hSource,hU,hCase,hStep⟩ :=
    closing_b581_row107_q9_two_five_three_steps
      Q B U n hWhole hB9 hC10 hQ11Ten hQ9Ten hTailThree
  obtain ⟨_,U7,hQ7,hCut⟩ :=
    closing_q9_two_five_phase8_data Q B n hWhole hQ9Ten
  have hMidTake : (U7++[4]).take 10=[11,10,7,8,8,1,2,5,5,6] := by
    simpa only [hQ7,List.drop_succ_cons,List.drop_zero] using hQ7Middle
  have hMiddle : ∃ W, U7++[4]=[11,10,7,8,8,1,2,5,5,6]++W ∧
      Terminal16State (W++[10]) 4 ∧
      AlignedPaddedState W ((Q 9).drop 10++[16]) 0 0 0 4 8 1 ∧
      paddedScan (aligned W 0 0) 1 0
        (3+exitCarry (aligned W 0 0).reverse 0) 8=(Q 9).drop 10++[16] := by
    rcases hCut with ⟨W,hWord,hState,hMap,hScan⟩ | hMiddle |
        ⟨W,hWord,hState,hMap,hScan⟩
    · have hTaken : ([11,10,7,8,8,1,2,5,5,2] : List Nat)=
          [11,10,7,8,8,1,2,5,5,6] := by
        simpa only [hWord,List.cons_append,List.nil_append,
          List.take_succ_cons,List.take_zero] using hMidTake
      have hDifferent : ([11,10,7,8,8,1,2,5,5,2] : List Nat)≠
          [11,10,7,8,8,1,2,5,5,6] := by decide
      exact False.elim (hDifferent hTaken)
    · exact hMiddle
    · have hTaken : ([11,10,7,8,8,1,6,10,10,6] : List Nat)=
          [11,10,7,8,8,1,2,5,5,6] := by
        simpa only [hWord,List.cons_append,List.nil_append,
          List.take_succ_cons,List.take_zero] using hMidTake
      have hDifferent : ([11,10,7,8,8,1,6,10,10,6] : List Nat)≠
          [11,10,7,8,8,1,2,5,5,6] := by decide
      exact False.elim (hDifferent hTaken)
  obtain ⟨W,hWord,hState,hMap,hScan⟩ := hMiddle
  obtain ⟨hFour,F,E,hW,hV,hFState,hEState,hFMap,hEMap,hFScan⟩ :=
    phase8_middle_phase10_small_head_coupled W V D x hState
      (by simpa only [hSource,List.cons_append] using hMap)
      (by simpa only [hSource,List.cons_append] using hScan) hStep
  have hFullWord : U7++[4]=[11,10,7,8,8,1,2,5,5,6]++(13::F) :=
    hWord.trans (congrArg (fun X : List Nat => [11,10,7,8,8,1,2,5,5,6]++X) hW)
  have hSourceWord : (Q 9).drop 10=10::15::E :=
    hSource.trans (congrArg (fun X : List Nat => 10::X) hV)
  exact ⟨hKeep,hData,U7,F,E,D,hQ7,hFullWord,hSourceWord,
    by simpa only [hFour] using hU,
    by simpa only [hFour] using hCase,
    hFState,hEState,hFMap,hEMap,hFScan⟩

#print axioms closing_b581_row107_two_five_middle_three
end B581Q9TwoFiveMiddleSameWord
end UniformCapLeftTailDynamics
