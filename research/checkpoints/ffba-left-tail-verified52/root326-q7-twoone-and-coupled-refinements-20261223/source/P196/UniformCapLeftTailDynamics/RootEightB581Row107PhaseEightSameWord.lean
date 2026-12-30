import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightTwoOne
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9TwoOneSameWord

/-! The actual SAME Q/B/n phase8 consequence and its row107 exclusion.
The Q9 cut10 is independent of n. The earlier complete phase6/8 parent
and the complete phase10/12/14/16/18 record are used without changing words.
Self-referential cuts are transported by finite congrArg/Eq.trans only.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSevenNineSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Row107Q9TwoOneCut B581Row107Q9TwoOneSameWord
open B581Row107PhaseEightTwoOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightSameWord

theorem closing_q9_two_one_next_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9TwoOnePrefix) :
    ClosingOpeningWholeState Q B n ∧
      ∃ Y, (Q 9).drop 10=0::Y := by
  have hSeven : PhaseSevenNinePredecessorPrefix Q B n := hWhole.1.1.1.1.1
  have hQ8 := hSeven.1.2.1
  rcases hSeven.2 with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hQ8
  let H := (Q 9).drop 10
  have hQ9Split : Q 9=q9TwoOnePrefix++H := by
    dsimp only [H]
    rw [←hQ9Ten,List.take_append_drop]
  have hFixedMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      (q9TwoOnePrefix++H)++[16] :=
    hMapV.trans (congrArg (fun W : List Nat => W++[16]) hQ9Split)
  have hZero : ∃ Y, H=0::Y :=
    phase8_q9_two_one_forces_zero V H hV hImage hStateV hVr
      (by simpa only [q9TwoOnePrefix,List.append_assoc] using hFixedMap)
  exact ⟨hWhole,hZero⟩

theorem closing_b581_row107_q9_two_one_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9TwoOnePrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix) :
    False := by
  obtain ⟨Y,hZero⟩ := (closing_q9_two_one_next_zero Q B n hWhole hQ9Ten).2
  have hData := (closing_b581_row107_q9_two_one_refinement
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten).2
  rcases hData.earlier.six_next hQ11Ten with hThree | hSeven
  · obtain ⟨U,hK,hUState,hUMap⟩ := hThree
    obtain ⟨V,hFive,hVState,hVMap⟩ := hData.three_five U hK
    have hBad : (0:Nat)=5 := (List.cons.inj (hZero.symm.trans hFive)).1
    omega
  · obtain ⟨U,hK,hUState,hUMap⟩ := hSeven
    have hHeadMap : AlignedPaddedState ((Q 9).drop 10)
        (7::(U++[10])) 0 1 1 2 4 0 :=
      { source_bounded := hData.source_bounded
        image_bounded := hData.image_bounded
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hData.source_reverse
        source_reverse_bit := by decide
        scan := ⟨0,2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 0 1).reverse 1,
          by decide,by omega,
          by simpa only [hK,List.cons_append] using hData.phase10_residual⟩ }
    have hNonempty : U++[10]≠[] := by
      intro hn
      have hh := congrArg List.length hn
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    obtain ⟨x,T,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step ((Q 9).drop 10) (U++[10])
        0 1 1 2 4 0 5 hHeadMap hNonempty (by decide) (by decide)
    have hxZero : (0:Nat)=x := (List.cons.inj (hZero.symm.trans hWord)).1
    omega

end B581Row107PhaseEightSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightSameWord.closing_q9_two_one_next_zero
#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightSameWord.closing_b581_row107_q9_two_one_impossible
