import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineBothCoupledSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581SameWordSourceImageBounds
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwelveFourteenTransport
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseSixteenOppositeDataCut

/-! Attach the shared phase12/14/16 U9 transport to the original five guards.
Every source, image and target is taken from the SAME original Q/B/n trace.
The complete earlier disjunction and all literal terminal borders remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroNineSameWord B581Row107ZeroNineBothCoupledSameWord
open PhaseFifteenB581Row107SameWordResidual B581SameWordSourceImageBounds
open B581U9PhaseTwelveFourteenTransport B581U9PhaseSixteenOppositeDataCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineLateSixteenSameWord

structure ZeroNineLateSixteenData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineBothCoupledData Q B
  row107 : B581Row107SameWordData Q B
  bounds : B581WholeSourceImageBounds Q B
  image_port_zero : exitCarry (aligned (B.drop 9) 1 1).reverse 1=0
  target_port_one : exitCarry ((Q 17).drop 9).reverse 1=1
  late : ∃ J L M N : List Nat,
    (Q 11).drop 10=7::9::9::J ∧
    ((Q 13).drop 10).tail=15::18::L ∧
    (B.drop 9).tail=1::(10+exitCarry L.reverse 0)::M ∧
    B.drop 9=9::1::(10+exitCarry L.reverse 0)::M ∧
    bounded L ∧ bounded M ∧ bounded N ∧
    exitCarry L.reverse 0≤1 ∧ exitCarry M.reverse 1≤1 ∧
    Terminal16State (J++[10,13]) 1 ∧
    Terminal16State (L++[4,10]) 9 ∧
    AlignedPaddedState J (L++[4]) 0 1 0 9 2 0 ∧
    paddedScan (aligned J 0 1) 1 0
      (8+exitCarry (aligned J 0 1).reverse 0) 2=L++[4] ∧
    AlignedPaddedState L (M++[16]) 1 0 0
      (8+exitCarry L.reverse 0) 8 (exitCarry L.reverse 0) ∧
    paddedScan (aligned L 1 0) 1 0
      (7+exitCarry L.reverse 0+exitCarry (aligned L 1 0).reverse 0) 8=M++[16] ∧
    (Q 17).drop 9=18::13::
      (4+(2*exitCarry L.reverse 0+exitCarry M.reverse 1))::N ∧
    (Q 17).drop 11=(4+(2*exitCarry L.reverse 0+exitCarry M.reverse 1))::N ∧
    Terminal16State (N++[13]) (2*exitCarry L.reverse 0+exitCarry M.reverse 1) ∧
    AlignedPaddedState M N 1 1 1
      (2*exitCarry L.reverse 0+exitCarry M.reverse 1) 4 (exitCarry M.reverse 1) ∧
    paddedScan (aligned M 1 1) 0 1
      (2*exitCarry L.reverse 0+exitCarry M.reverse 1+
        exitCarry (aligned M 1 1).reverse 1) 4=N ∧
    exitCarry ((Q 17).drop 11).reverse 1=0

theorem closing_b581_row107_zero_nine_late_sixteen_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineLateSixteenData Q B := by
  have hOld := closing_b581_row107_zero_nine_both_coupled_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBase : ZeroNineData Q B := hOld.2.2.earlier.earlier.earlier.earlier
  have hRow : B581Row107SameWordData Q B :=
    (closing_b581_row107_same_word_residual Q B n hWhole hB9 hC10).2.2
  have hBounds : B581WholeSourceImageBounds Q B :=
    (closing_b581_whole_source_image_bounds Q B n hWhole hB9).2
  obtain ⟨S,F,E,J,Z,C,hQ7,hS,hQ9,hQ11,hQ5,hQ3,hC6,
    hZState,hZMap,hZExact,hFState,hFMap,hFExact,hEState,hEMap,hEExact,
    hJReverse,hFHeads,hJState,hJMap,hCState,hCMap,hCImage,hCExact,hCCases⟩ :=
    hBase.coupled
  obtain ⟨L,hTWord,hJStateTail,hLState,hJLMap,hJLExact⟩ :=
    phase12_double_nine_complete_cut J ((Q 13).drop 10).tail
      hJReverse hJState hJMap hRow.source_terminal_six
  have hL : bounded L := by
    intro a ha
    apply hRow.source_suffix_bounded a
    rw [hRow.source_nine,hTWord]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 15 (List.mem_cons_of_mem 18 ha))
  have hImage14 : bounded (aligned (15::18::L) 0 0) := by
    intro a ha
    apply hRow.image_suffix_bounded a
    rw [hRow.source_image_nine,hTWord]
    exact List.mem_cons_of_mem 9 ha
  have hW : bounded (B.drop 9).tail := by
    intro a ha
    apply hBounds.suffix_bounded a
    rw [hRow.target_nine]
    exact List.mem_cons_of_mem 9 ha
  have hImage16 : bounded (aligned (9::(B.drop 9).tail) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 1 1))
      hRow.target_nine) hBounds.image_suffix_bounded
  obtain ⟨M,hWWord,hM,hs,hLMMap,hLMExact,hZero⟩ :=
    phase14_fifteen_eighteen_complete_cut L (B.drop 9).tail
      hL hImage14 hW hImage16
      (by simpa only [hTWord] using hRow.phase14_tail_map)
  have hBWord : B.drop 9=9::1::(10+exitCarry L.reverse 0)::M :=
    hRow.target_nine.trans
      (congrArg (fun A : List Nat => 9::A) hWWord)
  have hZeroB : exitCarry (aligned (B.drop 9) 1 1).reverse 1=0 :=
    Eq.mp (congrArg (fun A : List Nat =>
      exitCarry (aligned A 1 1).reverse 1=0) hRow.target_nine.symm) hZero
  obtain ⟨hEPort,N,hVWord,hDropEleven,hN,hm,hNState,hMNMap,hMNExact,hNReverse⟩ :=
    b581_u9_phase16_opposite_complete_cut B (Q 17) (Q 19) M
      (exitCarry L.reverse 0) hs hM hBounds.row17_bounded
      hBounds.image_suffix_bounded hRow.phase16_18 hBWord hZeroB
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      row107 := hRow
      bounds := hBounds
      image_port_zero := hZeroB
      target_port_one := hEPort
      late := ⟨J,L,M,N,hQ11,hTWord,hWWord,hBWord,hL,hM,hN,hs,hm,
        hJStateTail,hLState,hJLMap,hJLExact,hLMMap,hLMExact,
        hVWord,hDropEleven,hNState,hMNMap,hMNExact,hNReverse⟩ }⟩

#print axioms closing_b581_row107_zero_nine_late_sixteen_data
end B581Row107ZeroNineLateSixteenSameWord
end UniformCapLeftTailDynamics
