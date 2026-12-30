import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9TwoOneSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSixHeadExclusion

/-! The additional Q11 next-head6 exclusion on the SAME Q9 [...,2,1] arm.
The original whole parent, fixed cuts, endpoints and all earlier maps
remain attached. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107Q9TwoOneCut
open B581Row107Q9TwoOneSameWord B581Row107PhaseTwelveSixHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9TwoOneNoSixSameWord

theorem closing_b581_row107_q9_two_one_no_six
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9TwoOnePrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9TwoOneData Q B ∧
      ∀ U : List Nat, (Q 11).drop 10=3::U → U.headD 0≠6 := by
  have hData := (closing_b581_row107_q9_two_one_refinement Q B n
    hWhole hB9 hC10 hQ9Ten hQ11Ten).2
  have hRow := hData.earlier.earlier
  let R := ((Q 13).drop 10).tail
  have hR : bounded R := fun z hz => hRow.source_suffix_bounded z
    (by rw [hRow.source_nine]; exact List.mem_cons_of_mem 9 hz)
  have hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0) := by
    intro z hz
    apply hRow.image_suffix_bounded z
    rw [hRow.source_image_nine]
    exact List.mem_cons_of_mem 9 hz
  refine ⟨hWhole,hData,?_⟩
  intro U hK hSix
  cases U with
  | nil =>
    change (0:Nat)=6 at hSix
    omega
  | cons u D =>
    have hu : u=6 := by simpa only [List.headD_cons] using hSix
    subst u
    obtain ⟨V,hQ9Tail,hVState,hVMap⟩ := hData.three_five (6::D) hK
    have hSource :
        Terminal16State ((6::D)++[10,13]) 1 ∧
          AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0 := by
      rcases hData.earlier.six_next hQ11Ten with hFirst | hSecond
      · obtain ⟨T,hWord,hT,hTMap⟩ := hFirst
        have hTail : (6::D)=T := (List.cons.inj (hK.symm.trans hWord)).2
        rw [hTail]
        exact ⟨hT,hTMap⟩
      · obtain ⟨T,hWord,hT,hTMap⟩ := hSecond
        have hBad : (3:Nat)=7 := (List.cons.inj (hK.symm.trans hWord)).1
        omega
    exact phase10_state_five_phase12_source_six_row107_impossible V D R
      hVState hVMap hSource.1 hSource.2 hR hRImage
      hRow.source_terminal_six hRow.source_tail_reverse hRow.image_tail_reverse

end B581Row107Q9TwoOneNoSixSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107Q9TwoOneNoSixSameWord.closing_b581_row107_q9_two_one_no_six
