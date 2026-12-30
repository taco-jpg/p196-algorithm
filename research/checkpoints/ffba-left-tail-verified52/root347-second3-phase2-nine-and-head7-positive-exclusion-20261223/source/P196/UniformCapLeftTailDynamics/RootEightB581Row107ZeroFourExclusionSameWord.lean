import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroFourSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroFourNextCut
import P196.UniformCapLeftTailDynamics.RootEightB581C6ThirteenSmallExclusion
import P196.UniformCapLeftTailDynamics.RootEightZeroPadPositiveTargetHeadNine
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseEightNinePositiveTerminalNineExclusion

/-! Exclude the original guarded H0/U4 branch using its SAME phase4/6/8/10 words.
No guard or suffix is replaced. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581PhaseSixC6TwelveElevenNineCut
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroFourSameWord
open B581Row107ZeroFourNextCut B581C6ThirteenSmallExclusion
open ZeroPadPositiveTargetHeadNine B581PhaseEightNinePositiveTerminalNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroFourExclusionSameWord

theorem zero_four_data_impossible
    (Q : Nat → List Nat) (B : List Nat) (hFour : ZeroFourData Q B) : False := by
  obtain ⟨S,F,C,D,Y,V,hSeven,hSource,hQ9,hQ11,hQ5,hQ3,hC6,
      hYState,hYMap,hYScan,hFState,hFMap,hFScan,
      hCState,hCMap,hCScan,hDState,hUMap⟩ := hFour.coupled
  obtain ⟨hCStateAgain,hCMapAgain,hCScanAgain,hEight,hSix⟩ :=
    phase8_phase10_phase6_zero_four_complete_cut F C D Y
      hFState hFMap hFScan hCState hCMap hCScan hYState hYMap hYScan
  rcases hSix with ⟨A,Z,hF8,hY139,hZState,hZMap,hZScan⟩ |
      ⟨A,Z,hF9,hY1310,hZState,hZMap,hZScan⟩ |
      ⟨A,Z,hF8,hY189,hZState,hZMap,hZImage,hZScan⟩
  · exact c6_twelve_double_ten_thirteen_small_impossible
      V Z ((Q 7).drop 11) 9 (Or.inl rfl)
      (by simpa only [hY139] using hC6)
  · exact c6_twelve_double_ten_thirteen_small_impossible
      V Z ((Q 7).drop 11) 10 (Or.inr rfl)
      (by simpa only [hY1310] using hC6)
  · rcases hEight with ⟨G,E,hFEight,hCNine,hGNe,hGState,hEState,hEReverse,hGMap,hGScan⟩ |
        ⟨G,E,hFNine,hRest⟩ | ⟨G,E,hFNine,hRest⟩
    · have hAG : A=G := (List.cons.inj (hF8.symm.trans hFEight)).2
      have hGHead : G.headD 0=9 :=
        phase6_zero_pad_positive_target_head_nine Z G
          hGMap.source_bounded hGMap.source_reverse
          (by simpa only [hAG] using hZScan)
      have hEBounded : bounded E := fun z hz => hCMap.source_bounded z
        (by rw [hCNine]; exact List.mem_cons_of_mem 9 hz)
      exact phase8_source_nine_positive_terminal_nine_impossible G E
        hGMap hGScan hEState hEBounded hEReverse hGHead
    · have hBad : (8 : Nat)=9 := (List.cons.inj (hF8.symm.trans hFNine)).1
      omega
    · have hBad : (8 : Nat)=9 := (List.cons.inj (hF8.symm.trans hFNine)).1
      omega

theorem closing_b581_row107_zero_nine_only
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ∀ U : List Nat, (Q 11).drop 10=7::U → U.headD 0=9 := by
  obtain ⟨hWholeAgain,hBase,hCases⟩ :=
    closing_b581_row107_zero_four_cases Q B n
      hWhole hB9 hC10 hQ9Ten hQ11Ten
  rcases hCases with ⟨U,hU,hNine⟩ | hFour
  · refine ⟨hWholeAgain,hBase,?_⟩
    intro W hW
    have hWU : W=U := (List.cons.inj (hW.symm.trans hU)).2
    simpa only [hWU] using hNine
  · exact False.elim (zero_four_data_impossible Q B hFour)

#print axioms zero_four_data_impossible
#print axioms closing_b581_row107_zero_nine_only
end B581Row107ZeroFourExclusionSameWord
end UniformCapLeftTailDynamics
