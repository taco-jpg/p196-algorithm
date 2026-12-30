import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSmallHead
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorSameWord

/-! The common four-head restriction on the SAME complete row107 parent.
No Q9 prefix or extra carry condition is assumed. The original Q/B/n and
full survivor record are preserved. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Row107PhaseTwelveSmallHeadScalar B581Row107PhaseTwelveSmallHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTwelveSmallHeadSameWord

theorem closing_b581_row107_three_head_cases
    (Q : Nat → List Nat) (B U : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix)
    (hTailThree : (Q 11).drop 10=3::U) :
    ClosingOpeningWholeState Q B n ∧
      B581Row107Q11SurvivorData Q B ∧
      ∃ x D, U=x::D ∧ PhaseTwelveSurvivingHeadCase
        x (exitCarry D.reverse 1) (((Q 13).drop 10).tail.headD 0) := by
  have hData :=
    (closing_b581_row107_survivor_next Q B n hWhole hB9 hC10).2
  let R := ((Q 13).drop 10).tail
  have hR : bounded R := fun z hz => hData.earlier.source_suffix_bounded z
    (by rw [hData.earlier.source_nine]; exact List.mem_cons_of_mem 9 hz)
  have hRImage : bounded (aligned R 0 0) := by
    intro z hz
    apply hData.earlier.image_suffix_bounded z
    rw [hData.earlier.source_image_nine]
    exact List.mem_cons_of_mem 9 hz
  have hThree :
      Terminal16State (U++[10,13]) 1 ∧
        AlignedPaddedState U (R++[4]) 0 1 0 6 2 0 := by
    rcases hData.six_next hQ11Ten with hFirst | hSecond
    · obtain ⟨T,hWord,hTerminal,hMap⟩ := hFirst
      have hTail : U=T := (List.cons.inj (hTailThree.symm.trans hWord)).2
      rw [hTail]
      exact ⟨hTerminal,hMap⟩
    · obtain ⟨T,hWord,hTerminal,hMap⟩ := hSecond
      have hBad : (3:Nat)=7 := (List.cons.inj (hTailThree.symm.trans hWord)).1
      omega
  exact ⟨hWhole,hData,complete_phase12_state_one_head_cases U R
    hThree.1 hThree.2 hR hRImage hData.earlier.source_terminal_six
    hData.earlier.source_tail_reverse hData.earlier.image_tail_reverse⟩

#print axioms closing_b581_row107_three_head_cases
end B581Row107PhaseTwelveSmallHeadSameWord
end UniformCapLeftTailDynamics
