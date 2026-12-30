import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenB581Row107Residual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixSameWordRestrictions
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB581SameWordOppositeCarries

/-! Conditional row107 refinement on the SAME original Q/B/n.
The original parameter n stays independent of the fixed cuts 10 and 9.
Both residual bits are derived from the complete phase14 target word.
The entire phase16/18 opposite-carry record stays unchanged; neither
of its two branches is discarded. No complete six-row cover is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseThirteenFifteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseThirteenCommonSixSameWordRestrictions
open PhaseSixteenEighteenB581ForwardSources
open PhaseSixteenB581ResidualOppositeCarries
open PhaseFifteenB581SameWordOppositeCarries PhaseFourteenB581Row107Residual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenB581Row107SameWordResidual

structure B581Row107SameWordData (Q : Nat → List Nat) (B : List Nat) : Prop where
  phase14 : PhaseThirteenFifteenEndpointData Q B 10
  phase16_18 : B581PhaseSixteenOppositeData B (Q 17) (Q 19)
  common_terminal : Q13CommonSixTerminalData Q
  source_prefix : (Q 13).take 10=q13B581Row107
  target_prefix : B.take 9=b581Prefix
  source_suffix_bounded : bounded ((Q 13).drop 10)
  image_suffix_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 0 0)
  source_reverse : exitCarry ((Q 13).drop 10).reverse 0=1
  image_reverse : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 0 0).reverse 0=1
  phase14_residual_map :
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 0 0)
      0 0 0 8=B.drop 9++[16]
  source_terminal_three : Terminal16State ((Q 13).drop 10++[4,10]) 3
  source_nine : (Q 13).drop 10=9::((Q 13).drop 10).tail
  source_tail_reverse : exitCarry ((Q 13).drop 10).tail.reverse 0=1
  source_image_nine :
    N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 0 0=
      9::N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10).tail 0 0
  image_tail_reverse : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10).tail 0 0).reverse 0=1
  source_terminal_six : Terminal16State (((Q 13).drop 10).tail++[4,10]) 6
  target_nine : B.drop 9=9::(B.drop 9).tail
  target_tail_reverse : exitCarry (B.drop 9).tail.reverse 1=0
  phase14_tail_map :
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10).tail 0 0)
      0 0 0 8=(B.drop 9).tail++[16]
  source_strict_length : 10<(Q 13).length
  target_strict_length : 9<B.length

theorem closing_b581_row107_same_word_residual
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧ B581Row107SameWordData Q B := by
  obtain ⟨_,hTrace,hOpposite⟩ :=
    closing_b581_phase16_opposite_carries Q B n hWhole hB9
  have hCommon :=
    (closing_q13_common_six_terminal_restrictions Q B n hWhole).2
  have hk : 10<=(Q 13).length := by
    have hTake := List.length_take_le' 10 (Q 13)
    simpa only [hC10,q13B581Row107,List.length_cons,List.length_nil] using hTake
  have hPhase14 :=
    (closing_phase13_seeded_phase15_endpoint_compatibility Q B n 10 hWhole hk).2
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hParent : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hC : bounded (Q 13) := hParent.2.2.1
  have hD : bounded (Q 14) := hParent.2.2.2.1
  let R := (Q 13).drop 10
  let W := B.drop 9
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hR : bounded R := by
    intro x hx
    apply hC x
    rw [←List.take_append_drop 10 (Q 13)]
    exact List.mem_append.mpr (Or.inr hx)
  have hr : exitCarry R.reverse 0<=1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hSourceSplit : Q 13=q13B581Row107++R := by
    rw [←hC10,List.take_append_drop]
  have hTargetSplit : B=b581Prefix++W := by
    rw [←hB9,List.take_append_drop]
  have hForward : exitCarry q13B581Row107 0=0 := by rfl
  have hImageWord :
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0 := by
    exact hPhase14.image_alignment.trans
      (congrArg (fun C : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned C 0 0) hSourceSplit)
  have hImageSplit : Q 14=row107Image (exitCarry R.reverse 0)++H := by
    calc
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0 :=
        hImageWord
      _=row107Image (exitCarry R.reverse 0)++H := by
        rw [aligned_append,hForward,row107_fixed_aligned _ hr]
  have hH : bounded H := by
    intro x hx
    apply hD x
    rw [hImageSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hSeededSplit : (11::B)++[16]=((11::b581Prefix)++W)++[16] := by
    simpa only [List.cons_append] using
      (congrArg (fun C : List Nat => (11::C)++[16]) hTargetSplit)
  have hMap :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0) 0 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0).reverse 0) 8=
        ((11::b581Prefix)++W)++[16] := by
    simpa only [hImageWord,hSeededSplit] using hPhase14.complete_map
  obtain ⟨hSourceReverse,hImageReverse,hResidual⟩ :=
    b581_row107_phase14_same_residual R W hR hH hMap
  have hStateThree : Terminal16State (R++[4,10]) 3 := hCommon.row107 hC10
  obtain ⟨hSourceNine,hTailSource,hImageNine,hTailImage,hStateSix⟩ :=
    row107_state_three_source_image_nine R hR hH hStateThree
      hSourceReverse hImageReverse
  obtain ⟨hTargetNine,hTargetTailReverse,hTailMap⟩ :=
    row107_zero_pad_same_target_nine R W hImageNine hTailImage hResidual
      hOpposite.earlier.source_residual_reverse
  have hSourceLength : (Q 13).length=10+R.length := by
    simpa only [q13B581Row107,List.length_append,List.length_cons,List.length_nil]
      using congrArg List.length hSourceSplit
  have hTargetLength : B.length=9+W.length := by
    simpa only [b581Prefix,List.length_append,List.length_cons,List.length_nil]
      using congrArg List.length hTargetSplit
  have hRLength : R.length=R.tail.length+1 := by
    simpa only [List.length_cons] using congrArg List.length hSourceNine
  have hWLength : W.length=W.tail.length+1 := by
    simpa only [List.length_cons] using congrArg List.length hTargetNine
  have hSourceStrict : 10<(Q 13).length := by omega
  have hTargetStrict : 9<B.length := by omega
  exact ⟨hWhole,hTrace,
    { phase14 := hPhase14
      phase16_18 := hOpposite
      common_terminal := hCommon
      source_prefix := hC10
      target_prefix := hB9
      source_suffix_bounded := hR
      image_suffix_bounded := hH
      source_reverse := hSourceReverse
      image_reverse := hImageReverse
      phase14_residual_map := hResidual
      source_terminal_three := hStateThree
      source_nine := hSourceNine
      source_tail_reverse := hTailSource
      source_image_nine := hImageNine
      image_tail_reverse := hTailImage
      source_terminal_six := hStateSix
      target_nine := hTargetNine
      target_tail_reverse := hTargetTailReverse
      phase14_tail_map := hTailMap
      source_strict_length := hSourceStrict
      target_strict_length := hTargetStrict }⟩

#print axioms closing_b581_row107_same_word_residual
end PhaseFifteenB581Row107SameWordResidual
end UniformCapLeftTailDynamics
