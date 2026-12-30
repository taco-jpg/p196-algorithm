import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenSourceOnePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseEightTenCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SourceOnePositiveTailExclusion

/-! The original source1 branch has phase10 residual head5.
The two required terminal states are derived from the SAME retained
D7,8 and Z14,13 words. All original guards, prior data, full maps,
and physical borders remain. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroNineBothCoupledSameWord
open B581Row107U9SevenSourceOnePhysical
open B581U9SevenPhaseEightTenCut B581U9SourceOnePositiveTailExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenSourceOneFivePhysical

structure SourceOneFiveOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineSevenSourceOnePhysicalData Q B
  five :
    ∀ H T : List Nat,
      Q 1=[13,16,7,0,2,7,11,8,12,4,5,8,15]++H →
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++T →
      ∃ P A V K L R : List Nat,
        H=7::1::P ∧ T=8::A ∧
        Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++(14::13::V) ∧
        (Q 9).drop 10=0::4::5::2::L ∧
        (Q 11).drop 10=7::9::9::5::R ∧
        bounded P ∧ bounded A ∧ bounded V ∧ bounded K ∧ bounded L ∧
        exitCarry P.reverse 0=0 ∧ exitCarry L.reverse 1=0 ∧
        Terminal16State (P++[10]) 1 ∧ Terminal16State A 2 ∧
        Terminal16State (V++[10,13]) 8 ∧
        Terminal16State (L++[16,16]) 0 ∧
        AlignedPaddedState P (A++[16]) 0 0 0 2 8 0 ∧
        paddedScan (aligned P 0 0) 0 0
          (2+exitCarry (aligned P 0 0).reverse 0) 8=A++[16] ∧
        AlignedPaddedState A (V++[10]) 0 1 1 8 4 1 ∧
        paddedScan (aligned A 0 1) 1 1
          (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] ∧
        AlignedPaddedState V K 1 1 0 8 2 1 ∧
        paddedScan (aligned V 1 1) 0 0
          (8+exitCarry (aligned V 1 1).reverse 0) 2=K ∧
        AlignedPaddedState K (L++[16]) 1 0 0 0 8 1 ∧
        paddedScan (aligned K 1 0) 0 0
          (exitCarry (aligned K 1 0).reverse 0) 8=L++[16] ∧
        AlignedPaddedState L (R++[10]) 0 1 1 4 4 0 ∧
        paddedScan (aligned L 0 1) 0 1
          (4+exitCarry (aligned L 0 1).reverse 1) 4=R++[10]

theorem closing_b581_row107_u9_seven_source_one_five_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      SourceOneFiveOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_source_one_physical_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      five := ?_ }⟩
  intro H T hOne hThree
  obtain ⟨P,A,V,K,E,J,hHWord,hTWord,hQ5Physical,hQ9,hQ11,
      hP,hA,hV,hK,hPReverse,hPState,hPFrame,hPExact,hAFrame,hAExact,
      hVFrame,hVExact,hKReverse,hFState,hFFrame,hFExact,
      hEState,hEFrame,hEExact,hJReverse⟩ :=
    hOld.2.2.source_one H T hOne hThree
  have hTwentyTwo := hOld.2.2.earlier
  have hBoth : ZeroNineBothCoupledData Q B :=
    hTwentyTwo.earlier.earlier.earlier.earlier
  have hStates : Terminal16State A 2 ∧
      Terminal16State (V++[10,13]) 8 := by
    rcases hBoth.coupled with hFour|hDouble
    · obtain ⟨D,Z,F0,E0,J0,hQ3,_⟩ := hFour
      have hh := congrArg (fun X : List Nat => (X.drop 11).headD 0)
        (hQ3.symm.trans hThree)
      simp only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero,List.headD_cons] at hh
      have hFalse : False := by omega
      exact False.elim hFalse
    · obtain ⟨D,Z,F0,E0,J0,W,hQ3,hQ5,hDState,hDMap,hDExact,hQ1,
        hOpeningTerminal,hWForward,hWState,hWMap,hWExact,hInitialCases,
        hQ9Old,hQ11Old,hZState,hZMap,hZExact,hFStateOld,hFMapOld,hFExactOld,
        hEStateOld,hEMapOld,hEExactOld,hJReverseOld,hDNotSmall,hCases⟩ := hDouble
      have hDWord : D=7::8::A := by
        have hh := congrArg (fun X : List Nat => X.drop 13)
          (hQ3.symm.trans hThree)
        simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
          List.drop_zero,hTWord] using hh
      have hZWord : Z=14::13::V := by
        have hh := congrArg (fun X : List Nat => X.drop 13)
          (hQ5.symm.trans hQ5Physical)
        simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
          List.drop_zero] using hh
      have hDStateKeep : Terminal16State (7::8::A) 1 := by
        simpa only [hDWord] using hDState
      have hEightState : Terminal16State (8::A) 6 :=
        terminal16_normal_step (8::A) 1 7 hDStateKeep
          (by decide) (by decide)
      have hAState : Terminal16State A 2 :=
        terminal16_normal_step A 6 8 hEightState
          (by decide) (by decide)
      have hZStateKeep : Terminal16State (14::13::(V++[10,13])) 9 := by
        simpa only [hZWord,List.cons_append] using hZState
      have hThirteenState : Terminal16State (13::(V++[10,13])) 5 :=
        terminal16_normal_step (13::(V++[10,13])) 9 14 hZStateKeep
          (by decide) (by decide)
      have hVState : Terminal16State (V++[10,13]) 8 :=
        terminal16_normal_step (V++[10,13]) 5 13 hThirteenState
          (by decide) (by decide)
      exact ⟨hAState,hVState⟩
  obtain ⟨L,R,hEWord,hJWord,hLBit,hJHead,hL,hLState,
      hKFrame,hKExact,hLFrame,hLExact⟩ :=
    phase8_ten_nine_phase10_complete_cut (10::9::K) E J K rfl
      hKReverse hFFrame hFExact hEState hEFrame hEExact
  have hLZero : exitCarry L.reverse 1=0 := by
    have hNotOne : exitCarry L.reverse 1≠1 := by
      intro hPositive
      exact source_one_four_map_positive_tail_impossible P A V K L
        hPState hPFrame hPExact hStates.1 hAFrame hAExact
        hStates.2 hVFrame hVExact hKFrame hKExact hL hPositive
    omega
  have hJFive : J=5::R := by
    simpa only [hLZero,Nat.add_zero] using hJWord
  have hQ9Five : (Q 9).drop 10=0::4::5::2::L := by
    simpa only [hEWord] using hQ9
  have hQ11Five : (Q 11).drop 10=7::9::9::5::R := by
    simpa only [hJFive] using hQ11
  have hLFrameZero : AlignedPaddedState L (R++[10]) 0 1 1 4 4 0 := by
    simpa only [hLZero,Nat.add_zero] using hLFrame
  have hLExactZero : paddedScan (aligned L 0 1) 0 1
      (4+exitCarry (aligned L 0 1).reverse 1) 4=R++[10] := by
    simpa only [hLZero,Nat.add_zero] using hLExact
  exact ⟨P,A,V,K,L,R,hHWord,hTWord,hQ5Physical,hQ9Five,hQ11Five,
    hP,hA,hV,hK,hL,hPReverse,hLZero,hPState,hStates.1,hStates.2,hLState,
    hPFrame,hPExact,hAFrame,hAExact,hVFrame,hVExact,
    hKFrame,hKExact,hLFrameZero,hLExactZero⟩

#print axioms closing_b581_row107_u9_seven_source_one_five_physical
end B581Row107U9SevenSourceOneFivePhysical
end UniformCapLeftTailDynamics
