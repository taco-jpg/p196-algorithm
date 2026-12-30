import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFivePhysicalExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenCompleteCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseEightTenCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenLatePositivePorts

/-! Original D7 alone forces the SAME late source ports to1.
No Q1/source1 premise is added. The complete Late22 record and
joint-source5 exclusion remain, with all original guards.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9PhaseTwoCoupledSelection B581Row107ZeroNineBothCoupledSameWord
open B581Row107ZeroNineLateTwentyTwoSameWord B581Row107ZeroNineLateSixteenSameWord
open B581Row107U9SevenFivePhysicalExclusion B581U9SevenCompleteCut
open B581U9SevenPhaseEightTenCut B581U9SevenLatePositivePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPositivePortsPhysical

def U9SevenPositivePortsData (Q : Nat → List Nat) (B : List Nat) : Prop :=
  ∀ T : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++T →
    ∃ J L M N : List Nat,
      (Q 11).drop 10=7::9::9::J ∧
      ((Q 13).drop 10).tail=15::18::L ∧
      B.drop 9=9::1::11::M ∧
      (Q 17).drop 9=18::13::7::N ∧ (Q 17).drop 11=7::N ∧
      (J.headD 0=5 ∨ J.headD 0=6) ∧
      bounded L ∧ bounded M ∧ bounded N ∧
      exitCarry L.reverse 0=1 ∧ exitCarry M.reverse 1=1 ∧
      10≤L.headD 0 ∧ L.headD 0≤13 ∧ 10≤M.headD 0 ∧ M.headD 0≤17 ∧
      Terminal16State (J++[10,13]) 1 ∧ Terminal16State (L++[4,10]) 9 ∧
      AlignedPaddedState J (L++[4]) 0 1 0 9 2 0 ∧
      paddedScan (aligned J 0 1) 1 0
        (8+exitCarry (aligned J 0 1).reverse 0) 2=L++[4] ∧
      AlignedPaddedState L (M++[16]) 1 0 0 9 8 1 ∧
      paddedScan (aligned L 1 0) 1 0
        (8+exitCarry (aligned L 1 0).reverse 0) 8=M++[16] ∧
      Terminal16State (N++[13]) 3 ∧
      AlignedPaddedState M N 1 1 1 3 4 1 ∧
      paddedScan (aligned M 1 1) 0 1
        (3+exitCarry (aligned M 1 1).reverse 1) 4=N ∧
      exitCarry (7::N).reverse 1=0

structure U9SevenPositiveOriginalData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineLateTwentyTwoData Q B
  source5_excluded : ∀ P T : List Nat,
    Q 1=[13,16,7,0,2,7,11,8,12,4,5,8,15,7,5]++P →
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++T → False
  seven : U9SevenPositivePortsData Q B

theorem closing_b581_row107_u9_seven_positive_ports_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPositiveOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_five_physical_exclusion
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2.1
      source5_excluded := hOld.2.2.2
      seven := ?_ }⟩
  intro T hThree
  have hSixteen : ZeroNineLateSixteenData Q B :=
    hOld.2.2.1.earlier.earlier.earlier
  rcases hSixteen.earlier.coupled with hFour|hDouble
  · obtain ⟨D,Z,F,E,J,hQ3,_⟩ := hFour
    have hh := congrArg (fun A : List Nat => (A.drop 11).headD 0)
      (hQ3.symm.trans hThree)
    simp only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] at hh
    omega
  · obtain ⟨D,Z,F,E,J,W,hQ3,hQ5,hDState,hDMap,hDExact,hQ1,
      hOpeningTerminal,hWForward,hWState,hWMap,hWExact,hInitialCases,
      hQ9,hQ11,hZState,hZMap,hZExact,hFState,hFMap,hFExact,
      hEState,hEMap,hEExact,hJReverse,hDNotSmall,hCases⟩ := hDouble
    have hDWord : D=7::T := by
      have hh := congrArg (fun A : List Nat => A.drop 13)
        (hQ3.symm.trans hThree)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    have hDHead : D.headD 0=7 := by rw [hDWord]; rfl
    obtain ⟨A,V,K,hDComplete,hZWord,hFWord,hK,hKReverse,
        hAMap,hAExact,hVMap,hVExact⟩ :=
      phase4_phase6_phase8_u9_seven_complete_cut D Z F E
        hDHead hDState hZState hDMap hDExact hZMap hZExact hFMap hEState
    obtain ⟨U,R,hEWord,hJWord,ht,hJHeads,hU,hUState,
        hKMap,hKScan,hUMap,hUScan⟩ :=
      phase8_ten_nine_phase10_complete_cut F E J K
        hFWord hKReverse hFMap hFExact hEState hEMap hEExact
    obtain ⟨J0,L,M,N,hQ11Late,hTWord,hWWord,hBWord,hL,hM,hN,hs,hm,
        hJState,hLState,hJLMap,hJLExact,hLMMap,hLMExact,
        hVWord,hDropEleven,hNState,hMNMap,hMNExact,hNReverse⟩ := hSixteen.late
    have hSameJ : J0=J :=
      (List.cons.inj (List.cons.inj (List.cons.inj
        (hQ11Late.symm.trans hQ11)).2).2).2
    subst J0
    obtain ⟨hLPositive,hMPositive,hLLow,hLHigh,hMLow,hMHigh⟩ :=
      phase12_five_six_phase14_positive_ports J L M
        hJHeads hJLMap hJLExact hLMMap hLMExact hM
    have hBPositive : B.drop 9=9::1::11::M := by
      simpa only [hLPositive,Nat.reduceAdd] using hBWord
    have hQ17Positive : (Q 17).drop 9=18::13::7::N := by
      simpa only [hLPositive,hMPositive,Nat.reduceMul,Nat.reduceAdd] using hVWord
    have hDropPositive : (Q 17).drop 11=7::N := by
      simpa only [hLPositive,hMPositive,Nat.reduceMul,Nat.reduceAdd]
        using hDropEleven
    have hLMPositive : AlignedPaddedState L (M++[16]) 1 0 0 9 8 1 := by
      simpa only [hLPositive,Nat.reduceAdd] using hLMMap
    have hLMExactPositive : paddedScan (aligned L 1 0) 1 0
        (8+exitCarry (aligned L 1 0).reverse 0) 8=M++[16] := by
      simpa only [hLPositive,Nat.reduceAdd] using hLMExact
    have hNStatePositive : Terminal16State (N++[13]) 3 := by
      simpa only [hLPositive,hMPositive,Nat.reduceMul,Nat.reduceAdd] using hNState
    have hMNPositive : AlignedPaddedState M N 1 1 1 3 4 1 := by
      simpa only [hLPositive,hMPositive,Nat.reduceMul,Nat.reduceAdd] using hMNMap
    have hMNExactPositive : paddedScan (aligned M 1 1) 0 1
        (3+exitCarry (aligned M 1 1).reverse 1) 4=N := by
      simpa only [hLPositive,hMPositive,Nat.reduceMul,Nat.reduceAdd] using hMNExact
    have hNReversePositive : exitCarry (7::N).reverse 1=0 := by
      simpa only [hDropPositive] using hNReverse
    exact ⟨J,L,M,N,hQ11,hTWord,hBPositive,hQ17Positive,hDropPositive,
      hJHeads,hL,hM,hN,hLPositive,hMPositive,hLLow,hLHigh,hMLow,hMHigh,
      hJState,hLState,hJLMap,hJLExact,hLMPositive,hLMExactPositive,
      hNStatePositive,hMNPositive,hMNExactPositive,hNReversePositive⟩

#print axioms closing_b581_row107_u9_seven_positive_ports_physical
end B581Row107U9SevenPositivePortsPhysical
end UniformCapLeftTailDynamics
