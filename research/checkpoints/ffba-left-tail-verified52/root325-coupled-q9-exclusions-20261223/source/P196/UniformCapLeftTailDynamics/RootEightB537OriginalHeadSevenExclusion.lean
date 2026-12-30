import P196.UniformCapLeftTailDynamics.RootEightB537HeadSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537RawThreeMiddleSameWord

/-! Preserve the full original Q/B/n packet and append the common
E-head7 exclusion for raw3 and raw26. Every existing cut and port remains.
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
open PhaseEighteenPenultimate B537RawThreeMiddleSameWord
open B537HeadSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalHeadSevenExclusion

theorem closing_b537_original_zero_no_seven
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
          exitCarry ((Q 11).drop 10).tail.reverse 1=1)) ∧
      ((Q 17).drop 9).headD 0≠7 := by
  have hOld := closing_b537_raw_three_no_seven_positive_tail
    Q h B n R29 hWhole h29 hB9
  have hData := hOld.2.2.2.1
  have hNo := zero_residual_head_ne_seven
    ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
    hData.source_bounded hData.q13_bounded hData.b_bounded
    hData.phase12_image_bounded hData.phase14_image_bounded
    hData.heads.1 hData.heads.2.1 hData.heads.2.2.1
    hData.phase12_complete hData.phase14_complete hData.heads.2.2.2.2
  exact ⟨hOld.1,hOld.2.1,hOld.2.2.1,hData,
    hOld.2.2.2.2.1,hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2.1,
    hOld.2.2.2.2.2.2.2,hNo⟩

#print axioms closing_b537_original_zero_no_seven
end B537OriginalHeadSevenExclusion
end UniformCapLeftTailDynamics
