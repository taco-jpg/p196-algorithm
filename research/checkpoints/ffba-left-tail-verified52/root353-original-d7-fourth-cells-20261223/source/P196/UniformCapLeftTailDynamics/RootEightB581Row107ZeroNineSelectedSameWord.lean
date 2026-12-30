import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineOnlySameWord
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwoCoupledSelection

/-! Apply the phase2 selections on identical original tails. Both phase4 families and the complete prior record remain. SOURCE_ONLY_NATIVE_PENDING. -/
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
open B581Row107ZeroNineDoubleNineSameWord B581Row107ZeroNineOnlySameWord
open B581U9PhaseTwoCoupledSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineSelectedSameWord

structure ZeroNineSelectedData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineDoubleNineData Q B
  coupled :
    (∃ D Z : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,4,9]++D ∧
      Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++Z ∧
      Terminal16State D 6 ∧
      AlignedPaddedState D (Z++[10]) 0 1 1 9 4 1 ∧
      exitCarry (aligned D 0 1).reverse 1=0 ∧
      paddedScan (aligned D 0 1) 0 1 9 4=Z++[10]) ∨
    (∃ D Z F E J W : List Nat,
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
      PhaseTwoU9DoubleNineCases W D ∧
      (Q 9).drop 10=0::4::5::E ∧
      (Q 11).drop 10=7::9::9::J ∧
      Terminal16State (Z++[10,13]) 9 ∧
      AlignedPaddedState Z F 1 1 0 9 2 1 ∧
      paddedScan (aligned Z 1 1) 1 0
        (8+exitCarry (aligned Z 1 1).reverse 0) 2=F ∧
      Terminal16State (F++[10]) 9 ∧
      AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1 ∧
      paddedScan (aligned F 1 0) 0 0
        (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]) ∧
      Terminal16State (E++[16,16]) 2 ∧
      AlignedPaddedState E (J++[10]) 0 1 1 1 4 0 ∧
      paddedScan (aligned E 0 1) 1 1
        (exitCarry (aligned E 0 1).reverse 1) 4=J++[10] ∧
      exitCarry J.reverse 1=0 ∧
      ¬(D.headD 0=1 ∨ D.headD 0=2) ∧ U9SelectedPhaseTwoCases W D Z F)

theorem closing_b581_row107_zero_nine_selected_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineSelectedData Q B := by
  have hOld := closing_b581_row107_zero_nine_data_only
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  rcases hOld.2.2.coupled with hFour | hDouble
  · exact ⟨hOld.1,hOld.2.1,{ earlier := hOld.2.2, coupled := Or.inl hFour }⟩
  · obtain ⟨D,Z,W,hQ3,hQ5,hDState,hDMap,hDScan,hQ1,
        hLiteral,hWForward,hWState,hWMap,hWScan,hWCases⟩ := hDouble
    obtain ⟨S,F,E,J,Z0,C,hSeven,hSource,hQ9,hQ11,hOldQ5,hOldQ3,hC6,
        hZState,hZMap,hZScan,hFState,hFMap,hFScan,hEState,hEMap,hEScan,
        hJReverse,hFHeads,hUState,hUMap,hCLiteral,hCMap,hCImage,hCScan,hCases⟩ :=
      hOld.2.2.earlier.earlier.coupled
    have hZSame : Z0=Z := by
      have h := congrArg (fun L : List Nat => L.drop 13)
        (hOldQ5.symm.trans hQ5)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using h
    subst Z0
    obtain ⟨hNotSmall,hSelection⟩ := phase2_u9_complete_case_selection
      W D Z F E hWCases hDState hDMap hDScan hZState hZMap hZScan
        hFState hFMap hFScan hEState
    refine ⟨hOld.1,hOld.2.1,{ earlier := hOld.2.2, coupled := Or.inr ?_ }⟩
    exact ⟨D,Z,F,E,J,W,hQ3,hQ5,hDState,hDMap,hDScan,hQ1,
      hLiteral,hWForward,hWState,hWMap,hWScan,hWCases,hQ9,hQ11,
      hZState,hZMap,hZScan,hFState,hFMap,hFScan,hEState,hEMap,hEScan,
      hJReverse,hNotSmall,hSelection⟩

#print axioms closing_b581_row107_zero_nine_selected_data
end B581Row107ZeroNineSelectedSameWord
end UniformCapLeftTailDynamics
