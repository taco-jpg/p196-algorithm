import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNinePhaseTwoSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9SevenElevenEightTwelveCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9ExcessTwoFourFiveCut

/-! The original U9 phase2 word is joined to its SAME phase4 source tail.
Only the C=0,9,9,D branch receives the new complete cuts. The C=0,4,9,D
branch and the original U4/U6 alternatives remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroNineSameWord
open B581Row107ZeroNinePhaseTwoSameWord
open B581PhaseTwoU9SevenElevenEightTwelveCut B581PhaseTwoU9ExcessTwoFourFiveCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineDoubleNineSameWord

structure ZeroNineDoubleNineData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNinePhaseTwoData Q B
  coupled :
    (∃ D Z : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,4,9]++D ∧
      Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++Z ∧
      Terminal16State D 6 ∧
      AlignedPaddedState D (Z++[10]) 0 1 1 9 4 1 ∧
      exitCarry (aligned D 0 1).reverse 1=0 ∧
      paddedScan (aligned D 0 1) 0 1 9 4=Z++[10]) ∨
    (∃ D Z W : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9]++D ∧
      Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++Z ∧
      Terminal16State D 1 ∧
      AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0 ∧
      paddedScan (aligned D 0 1) 1 1
        (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10] ∧
      Q 1=[13,16,7,0,2,7,11,8,12,4,5]++W ∧
      Terminal16State (12::4::5::(W++[10])) 2 ∧
      exitCarry W 0=0 ∧ Terminal16State (W++[10]) 0 ∧
      AlignedPaddedState W (9::9::(D++[16])) 0 0 0 1 8 0 ∧
      paddedScan (aligned W 0 0) 1 0
        (exitCarry (aligned W 0 0).reverse 0) 8=9::9::(D++[16]) ∧
      PhaseTwoU9DoubleNineCases W D)

theorem closing_b581_row107_zero_nine_double_nine_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ((∃ U : List Nat, (Q 11).drop 10=7::U ∧
        (U.headD 0=4 ∨ U.headD 0=6)) ∨ ZeroNineDoubleNineData Q B) := by
  have hOld := closing_b581_row107_zero_nine_phase_two_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  rcases hOld.2.2 with hSmall | hNine
  · exact ⟨hWhole,hOld.2.1,Or.inl hSmall⟩
  · obtain ⟨C,Z,P,hQ3,hQ5,hCases,hQ1,hPForward,hPState,hPMap,hPScan⟩ :=
      hNine.coupled
    rcases hCases with ⟨D,hCWord,hDState,hDMap,hDImage,hDScan⟩ |
      ⟨D,hCWord,hDState,hDMap,hDScan⟩
    · have hQ3Final : Q 3=[12,12,10,6,4,10,8,11,13,14,0,4,9]++D := by
        simpa only [hCWord,List.cons_append,List.nil_append] using hQ3
      exact ⟨hWhole,hOld.2.1,Or.inr {
        earlier := hNine
        coupled := Or.inl ⟨D,Z,hQ3Final,hQ5,hDState,hDMap,hDImage,hDScan⟩ }⟩
    · obtain ⟨T,hPWord,hTForward,hTLiteral,hTMap,hTScan⟩ :=
        phase2_u9_source_two_seven_eleven_eight_twelve_cut P (9::D)
          hPForward hPState
          (by simpa only [hCWord,List.cons_append] using hPMap)
          (by simpa only [hCWord,List.cons_append] using hPScan)
      obtain ⟨W,hTWord,hWForward,hWState,hWMap,hWScan⟩ :=
        phase2_u9_excess_two_four_five_complete_cut T D hTForward hTLiteral
          (by simpa only [List.cons_append] using hTMap)
          (by simpa only [List.cons_append] using hTScan)
      have hWCases := phase2_u9_zero_terminal_double_nine_complete_cut W D
        hWForward hWState hWMap hWScan
      have hQ3Final : Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9]++D := by
        simpa only [hCWord,List.cons_append,List.nil_append] using hQ3
      have hQ1Final : Q 1=[13,16,7,0,2,7,11,8,12,4,5]++W := by
        simpa only [hPWord,hTWord,List.cons_append,List.nil_append] using hQ1
      have hLiteral : Terminal16State (12::4::5::(W++[10])) 2 := by
        simpa only [hTWord,List.cons_append] using hTLiteral
      exact ⟨hWhole,hOld.2.1,Or.inr {
        earlier := hNine
        coupled := Or.inr ⟨D,Z,W,hQ3Final,hQ5,hDState,hDMap,hDScan,
          hQ1Final,hLiteral,hWForward,hWState,hWMap,hWScan,hWCases⟩ }⟩

#print axioms closing_b581_row107_zero_nine_double_nine_data
end B581Row107ZeroNineDoubleNineSameWord
end UniformCapLeftTailDynamics
