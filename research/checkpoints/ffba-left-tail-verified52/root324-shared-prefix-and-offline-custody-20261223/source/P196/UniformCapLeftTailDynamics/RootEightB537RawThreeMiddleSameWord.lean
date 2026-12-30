import P196.UniformCapLeftTailDynamics.RootEightB537RawThreeMiddleExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalPhaseEighteenPenultimate

/-! Preserve the whole original B537 packet and phase18 right boundary,
while excluding the raw3 head7/positive-tail case at every tail length.
Both original raw rows and the independent cuts remain in the parent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseElevenThirteenEndpointCompatibility
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseEighteenPenultimate B537OriginalPhaseEighteenPenultimate
open B537RawThreeMiddleExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawThreeMiddleSameWord

theorem closing_b537_raw_three_no_seven_positive_tail
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseSixteenEighteenTrace Q B ∧
      PhaseEighteenTwentyTrace Q
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) ∧
      PhaseEighteenPenultimateData (Q 17) (Q 19) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        ¬(((Q 11).drop 10).headD 0=7 ∧
          exitCarry ((Q 11).drop 10).tail.reverse 1=1)) := by
  have hOld := closing_b537_original_zero_phase18_penultimate
    Q h B n R29 hWhole h29 hB9
  have hData := hOld.2.2.2.1
  have hNo :
      PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        ¬(((Q 11).drop 10).headD 0=7 ∧
          exitCarry ((Q 11).drop 10).tail.reverse 1=1) := by
    intro hRow hPair
    obtain ⟨hRHead,hRTail⟩ := hPair
    have hTerminal : Terminal16State ((Q 11).drop 10++[10,13]) 7 := by
      rcases hData.original_row_terminal with ⟨_,hFirst⟩ | ⟨hSecond,_⟩
      · exact hFirst
      · have hDistinct : b537Q11ZeroFirstRow≠b537Q11ZeroSecondRow := by decide
        exact False.elim (hDistinct (hRow.symm.trans hSecond))
    have hCTail : exitCarry ((Q 13).drop 10).tail.reverse 0=1 := by
      rcases hData.heads.2.2.2.2 with h6 | h70 | h71 | h80 | h81
      · have hx := h6.1
        omega
      · have hs := h70.2.1
        omega
      · exact h71.2.2.2.1
      · have hx := h80.1
        omega
      · have hx := h81.1
        omega
    exact raw_three_seven_reverse_one_impossible ((Q 11).drop 10) ((Q 13).drop 10)
      hData.source_bounded hData.q13_bounded hData.phase12_image_bounded
      hTerminal hRHead hRTail hCTail hData.phase12_complete
  exact ⟨hOld.1,hOld.2.1,hOld.2.2.1,hData,
    hOld.2.2.2.2.1,hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2,hNo⟩

#print axioms closing_b537_raw_three_no_seven_positive_tail
end B537RawThreeMiddleSameWord
end UniformCapLeftTailDynamics
