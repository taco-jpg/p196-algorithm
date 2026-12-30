import P196.UniformCapLeftTailDynamics.RootEightB581C6CoupledQ9SameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenFourHeadSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourFourResidual
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixResidualFourSixCorrelation
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixZeroThirteenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourEightSourceFourteen

/-! The original row107 guards eliminate the head4 alternative through
the SAME phase6/phase8 tail, with physical Q7 drop11 and appended4
explicitly identified. Original Q9 records remain returned.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107Q9FourThirteenSameWord
open B581Row107FourThirteenFourHeadSameWord B581Row107FourFourResidual
open B581C6CoupledQ9SameWord B581PhaseSixC6TwelveElevenNineCut
open B581PhaseSixResidualFourSixCorrelation B581PhaseSixZeroThirteenNineExclusion
open B581Row107FourEightSourceFourteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9FourThirteenHeadZeroSameWord

theorem closing_b581_row107_q9_four_thirteen_head_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9FourThirteenData Q B ∧
      ((Q 9).drop 10).headD 0=0 := by
  have hHeads := closing_b581_row107_q9_four_thirteen_four_head_cases
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hData := hHeads.2.1
  have hOriginal := hData.earlier.earlier
  let R := ((Q 13).drop 10).tail
  have hR : bounded R := by
    intro z hz
    apply hOriginal.source_suffix_bounded z
    rw [hOriginal.source_nine]
    exact List.mem_cons_of_mem 9 hz
  have hRImage : bounded (aligned R 0 0) := by
    intro z hz
    apply hOriginal.image_suffix_bounded z
    rw [hOriginal.source_image_nine]
    exact List.mem_cons_of_mem 9 hz
  obtain ⟨S,Z,U,hSeven,hSource,hResidual8,hK,hUState,hUMap,hCoupled⟩ :=
    hData.coupled
  refine ⟨hWhole,hData,?_⟩
  rcases hCoupled with
    ⟨T,A,hZFour,hZero,hTState,hTMap,hTScan,hAState,hAMap,hAScan⟩ |
    ⟨T,A,hZSix,hFour,hTState,hTMap,hTScan,hAState,hAMap,hAScan⟩
  · simpa only [hZero,List.headD_cons]
  · apply False.elim
    have hFourHead : ((Q 9).drop 10).headD 0=4 := by
      simp only [hFour,List.headD_cons]
    have hUHeads := hHeads.2.2 U hK hFourHead
    obtain ⟨_,_,hQ7Eleven,hSingle,K,V,hQ5,hQ3,hC6⟩ :=
      closing_q9_four_thirteen_c6_eleven_nine_data Q B n hWhole hQ9Ten
    have hQ7Word : Q 7=[8,11,10,7,8,8,1,6,10,11,9]++(Q 7).drop 11 := by
      calc
        Q 7=(Q 7).take 11++(Q 7).drop 11 := (List.take_append_drop 11 (Q 7)).symm
        _ =[8,11,10,7,8,8,1,6,10,11,9]++(Q 7).drop 11 :=
          congrArg (fun W : List Nat => W++(Q 7).drop 11) hQ7Eleven
    have hS : S=[11,10,7,8,8,1,6,10,11,9]++(Q 7).drop 11 := by
      have h : 8::S=8::([11,10,7,8,8,1,6,10,11,9]++(Q 7).drop 11) := by
        simpa only [List.cons_append,List.nil_append] using hSeven.symm.trans hQ7Word
      exact (List.cons.inj h).2
    have hZIdentity : Z=(Q 7).drop 11++[4] := by
      have h := congrArg (fun W : List Nat => W.drop 10) hSource
      simpa only [hS,phase8FourThirteenSourcePrefix,List.cons_append,List.nil_append,
        List.drop_succ_cons,List.drop_zero] using h.symm
    have hTarget : (Q 7).drop 11++[4]=6::T := hZIdentity.symm.trans hZSix
    have hTNe : T≠[] := by
      intro hNil
      have hBad : (0 : Nat)=1 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hTMap.source_reverse
      omega
    obtain ⟨L,hKWord,hLState,hLMap,hLScan⟩ := hC6.2
    obtain ⟨x,X,s,k,hLWord,hCases,hXState,hXMap,hXScan⟩ :=
      phase6_terminal_nine_target_nine_complete_cut L ((Q 7).drop 11)
        hLState hLMap hLScan
    rcases hCases with hTen | hFifteen
    · exact phase6_terminal_one_target_six_impossible X T hTNe
        (by simpa only [hTen.1,Nat.reduceSub] using hXState)
        (by simpa only [hTarget,hTen.2.1] using hXMap)
    · have hXStateSix : Terminal16State (X++[10,13]) 6 := by
        simpa only [hFifteen.1,Nat.reduceSub] using hXState
      have hXMapSix : AlignedPaddedState X (6::T) 1 1 0 2 2 0 := by
        simpa only [hTarget,hFifteen.2.1] using hXMap
      have hXScanSix : paddedScan (aligned X 1 1) 1 0
          (1+exitCarry (aligned X 1 1).reverse 0) 2=6::T := by
        simpa only [hTarget,hFifteen.2.2,Nat.reduceSub] using hXScan
      obtain ⟨Y,hXY,hYState,hYMap,hYScan⟩ :=
        phase6_terminal_six_target_six_complete_cut X T hTNe
          hXStateSix hXMapSix hXScanSix
      rcases hUHeads with hUFour | hUEight
      · cases U with
        | nil =>
          change (0 : Nat)=4 at hUFour
          omega
        | cons u D =>
          have huFour : u=4 := by simpa only [List.headD_cons] using hUFour
          have hRaw := phase8_phase10_phase12_four_four_residual T A D R
            hTState hTMap hAState
            (by simpa only [huFour] using hAMap)
            (by simpa only [huFour] using hUState)
            (by simpa only [huFour] using hUMap)
            hR hRImage hOriginal.source_terminal_six
            hOriginal.source_tail_reverse hOriginal.image_tail_reverse
          obtain ⟨F,C,J,P,hTWord,_⟩ := hRaw.tail_data
          exact phase6_terminal_zero_target_thirteen_nine_impossible Y F
            hYState
            (by simpa only [hTWord] using hYMap)
            (by simpa only [hTWord] using hYScan)
      · cases U with
        | nil =>
          change (0 : Nat)=8 at hUEight
          omega
        | cons u D =>
          have huEight : u=8 := by simpa only [List.headD_cons] using hUEight
          obtain ⟨F,E,hTWord,hAWord⟩ :=
            phase8_phase10_four_eight_source_fourteen T A D
              hTState hTMap hAState
              (by simpa only [huEight,List.cons_append] using hAMap)
          exact phase6_zero_source_target_fourteen_impossible Y F
            (by simpa only [hTWord] using hYMap)
            (by simpa only [hTWord] using hYScan)

#print axioms closing_b581_row107_q9_four_thirteen_head_zero
end B581Row107Q9FourThirteenHeadZeroSameWord
end UniformCapLeftTailDynamics
