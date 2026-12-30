import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroHeadClassesSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroBranchHeadCut

/-! The original H0 branch is attached to its SAME earlier phase6 word.
The appended4 border is identified before peeling. All original guards
and complete phase4/phase6/phase8/phase10/phase12 data are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107Q9FourThirteenSameWord
open B581C6CoupledQ9SameWord B581PhaseSixC6TwelveElevenNineCut
open B581PhaseSixResidualFourSixCorrelation
open B581Row107ZeroHeadClassesSameWord B581Row107ZeroBranchHeadCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroPhaseSixSameWord

structure ZeroPhaseSixData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : B581Row107Q9FourThirteenData Q B
  head_zero : ((Q 9).drop 10).headD 0=0
  q7_prefix : (Q 7).take 11=[8,11,10,7,8,8,1,6,10,11,9]
  coupled : ∃ S T A U Y V : List Nat,
    Q 7=8::S ∧
    S++[4]=phase8FourThirteenSourcePrefix++(4::T) ∧
    (Q 7).drop 11++[4]=4::T ∧
    (Q 9).drop 10=0::A ∧
    (Q 11).drop 10=7::U ∧
    Q 5=[7,12,7,5,3,10,9,12,11,17,10,10]++Y ∧
    Q 3=[12,12,10,6,4,10,8,11]++V ∧
    C6TwelveElevenNineData V (11::17::10::10::Y) ((Q 7).drop 11) ∧
    Terminal16State (Y++[10,13]) 9 ∧
    AlignedPaddedState Y T 1 1 0 2 2 1 ∧
    paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=T ∧
    Terminal16State (T++[10]) 2 ∧
    AlignedPaddedState T (A++[16]) 0 0 0 1 8 1 ∧
    paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16] ∧
    Terminal16State (A++[16,16]) 1 ∧
    AlignedPaddedState A (U++[10]) 0 1 1 1 4 0 ∧
    paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10] ∧
    Terminal16State (U++[10,13]) 1 ∧
    AlignedPaddedState U (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0 ∧
    (U.headD 0=4 ∨ U.headD 0=6 ∨ U.headD 0=9) ∧
    (T.headD 0=10 ∨ T.headD 0=11)

theorem closing_b581_row107_zero_phase_six_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B := by
  have hHeads := closing_b581_row107_zero_head_cases
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hData := hHeads.2.1
  have hZero := hHeads.2.2.1
  obtain ⟨S,Z,U,hSeven,hSource,hResidual8,hUWord,hUState,hUMap,hCoupled⟩ :=
    hData.coupled
  have hUHeads := hHeads.2.2.2 U hUWord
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
  rcases hCoupled with
    ⟨T,A,hZFour,hZeroWord,hTState,hTMap,hTScan,hAState,hAMap,hAScan⟩ |
    ⟨T,A,hZSix,hFourWord,hTState,hTMap,hTScan,hAState,hAMap,hAScan⟩
  · have hTarget : (Q 7).drop 11++[4]=4::T := hZIdentity.symm.trans hZFour
    have hTNe : T≠[] := by
      intro hNil
      have hBad : (0 : Nat)=1 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hTMap.source_reverse
      omega
    have hUFour : 4≤U.headD 0 := by omega
    have hTHeads := phase8_phase10_zero_branch_source_head_cases T A U
      hTState hTMap hTScan hAMap hAScan hUFour
    obtain ⟨L,hKWord,hLState,hLMap,hLScan⟩ := hC6.2
    obtain ⟨x,X,s,k,hLWord,hCases,hXState,hXMap,hXScan⟩ :=
      phase6_terminal_nine_target_nine_complete_cut L ((Q 7).drop 11)
        hLState hLMap hLScan
    rcases hCases with hTen | hFifteen
    · have hXStateOne : Terminal16State (X++[10,13]) 1 := by
        simpa only [hTen.1,Nat.reduceSub] using hXState
      have hXMapFour : AlignedPaddedState X (4::T) 1 1 0 2 2 1 := by
        simpa only [hTarget,hTen.2.1] using hXMap
      have hXScanFour : paddedScan (aligned X 1 1) 0 0
          (2+exitCarry (aligned X 1 1).reverse 0) 2=4::T := by
        simpa only [hTarget,hTen.2.2,Nat.reduceSub] using hXScan
      obtain ⟨Y,hXY,hYState,hYMap,hYScan⟩ :=
        phase6_terminal_one_target_four_complete_cut X T hTNe
          hXStateOne hXMapFour hXScanFour
      have hKPhysical : K=11::17::10::10::Y := by
        simpa only [hLWord,hTen.1,hXY] using hKWord
      have hQ5Final : Q 5=[7,12,7,5,3,10,9,12,11,17,10,10]++Y := by
        simpa only [hKPhysical,List.cons_append,List.nil_append] using hQ5
      have hC6Final :
          C6TwelveElevenNineData V (11::17::10::10::Y) ((Q 7).drop 11) := by
        simpa only [hKPhysical] using hC6
      refine ⟨hWhole,{ earlier := hData, head_zero := hZero,
        q7_prefix := hQ7Eleven, coupled := ?_ }⟩
      exact ⟨S,T,A,U,Y,V,hSeven,
        by simpa only [hZFour] using hSource,
        hTarget,hZeroWord,hUWord,hQ5Final,hQ3,hC6Final,
        hYState,hYMap,hYScan,hTState,hTMap,hTScan,hAState,hAMap,hAScan,
        hUState,hUMap,hUHeads,hTHeads⟩
    · exact False.elim (phase6_terminal_six_target_four_impossible X T hTNe
        (by simpa only [hFifteen.1,Nat.reduceSub] using hXState)
        (by simpa only [hTarget,hFifteen.2.1] using hXMap))
  · have hBad : (4 : Nat)=0 := by
      simpa only [hFourWord,List.headD_cons] using hZero
    omega

#print axioms closing_b581_row107_zero_phase_six_data
end B581Row107ZeroPhaseSixSameWord
end UniformCapLeftTailDynamics
