import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondLateExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalFirstLateClosing
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalLateZeroCorrelation
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalPhaseEighteenTail
import P196.UniformCapLeftTailDynamics.RootEightB537SevenHeadLatePort

/-! The second-late contradiction forces the first late correlation
on the SAME original B537 parent, independently of the early head.
The existing phase18/20 supplier then bounds the actual phase17 tail head.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537LateZeroCorrelation B537OriginalLateZeroCorrelation
open B537OriginalFirstLateClosing B537OriginalSixHeadLateClosing
open B537OriginalSecondLateExclusion B537OriginalPhaseEighteenTail
open B537SevenHeadLatePort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalFirstLateForced

theorem closing_b537_original_first_late_forced
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25) ∧
      exitCarry ((Q 19).drop 9).reverse 0=0 ∧
      B537FirstLateClosingData Q R29 := by
  obtain ⟨hWholeKeep,hEntrance,hLate⟩ :=
    closing_b537_original_late_zero_correlation Q h B n R29 hWhole h29 hB9
  have hPort : exitCarry ((Q 19).drop 9).reverse 0=0 := by
    rcases hLate.correlations with hFirst|hSecond
    · exact hFirst.1
    · exact False.elim (b537_original_second_late_impossible
        Q B R29 h29 hEntrance hLate hSecond.1)
  exact ⟨hWholeKeep,hEntrance,hLate,hPort,
    b537_original_first_late_closing_of_port_zero Q B R29 h29 hEntrance hLate hPort⟩

theorem closing_b537_original_phase17_tail_head_le_seven
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ((Q 17).drop 9).headD 0≤7 := by
  obtain ⟨hWholeKeep,hEntrance,hLate,hPort,hClosing⟩ :=
    closing_b537_original_first_late_forced Q h B n R29 hWhole h29 hB9
  have h18 := b537_original_phase18_tail_of_entrance Q B R29 hEntrance
  have hUpper : ((Q 17).drop 9).headD 0≤9 := by
    cases hWord : (Q 17).drop 9 with
    | nil =>
        simpa only [hWord,List.headD_nil] using (show (0 : Nat)≤9 by decide)
    | cons e V =>
        have hSource : (e+exitCarry V.reverse 1)/10=0 := by
          simpa only [hWord,List.reverse_cons,exit_append,exitCarry]
            using h18.source_reverse_zero
        simpa only [hWord,List.headD_cons] using (show e≤9 by omega)
  by_cases hSmall : ((Q 17).drop 9).headD 0≤7
  · exact hSmall
  · have hPositive := phase18_eight_nine_phase20_positive_reverse
      ((Q 17).drop 9) ((Q 19).drop 9) ((Q 21).drop 9)
      h18.source_bounded h18.target_bounded hLate.a_tail_bounded
      h18.image_bounded hLate.s_image_bounded
      (by omega) hUpper h18.source_reverse_zero hLate.a_tail_reverse
      h18.scan hLate.phase20
    have hOne := hPositive.1
    omega

#print axioms closing_b537_original_first_late_forced
#print axioms closing_b537_original_phase17_tail_head_le_seven
end B537OriginalFirstLateForced
end UniformCapLeftTailDynamics
