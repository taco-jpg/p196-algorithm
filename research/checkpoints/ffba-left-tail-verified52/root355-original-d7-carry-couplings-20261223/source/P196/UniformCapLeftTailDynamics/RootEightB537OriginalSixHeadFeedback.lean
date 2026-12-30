import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSixHeadLateClosing
import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroSevenExclusion

/-! Feed the original first-arm phase26 positive port back through
the SAME phase18/20/22/24 maps. The Q17 residual head is6 and the
following reverse1 carry of B.drop9 is0. The complete seven prior
records and every original entrance guard remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentySixTwentyEightHighThreePrefixRows
open ClosingOpeningSameWordPredecessor
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537LateZeroCorrelation B537OriginalSixHeadLateZero
open B537OriginalSixHeadLateClosing B537LateZeroSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSixHeadFeedback

structure B537SixHeadFeedbackData (Q : Nat → List Nat) (B : List Nat) : Prop where
  q17_head_six : ((Q 17).drop 9).headD 0=6
  b_following_reverse_zero : exitCarry (B.drop 9).tail.reverse 1=0

theorem closing_b537_original_six_head_feedback
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hHead : ((Q 11).drop 10).headD 0=6) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧ B537ZeroOriginalResidualData Q B ∧
      B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25) ∧
      B537SixHeadLateData Q ∧ B537FirstLateClosingData Q R29 ∧
      B537SixHeadFeedbackData Q B := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hLate,hSix,hClosing⟩ :=
    closing_b537_original_six_head_late_closing Q h B n R29
      hWhole h29 hB9 hHead
  have h20Exact : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 19).drop 9) 0 0) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ((Q 19).drop 9) 0 0).reverse 0)
      8=(Q 21).drop 9++[16] := by
    simpa only [hSix.q19_reverse_zero,Nat.add_zero] using hLate.phase20
  have hNotSeven : ((Q 17).drop 9).headD 0≠7 := by
    intro hSeven
    exact b537_late_zero_phase18_seven_impossible
      ((Q 17).drop 9) ((Q 19).drop 9) ((Q 21).drop 9)
      ((Q 23).drop 8) ((Q 25).drop 8)
      hSix.q17_tail_bounded hSix.q19_tail_bounded hLate.a_tail_bounded
      hLate.p_tail_bounded hClosing.phase26.source_bounded
      hSix.q17_image_bounded hLate.s_image_bounded hLate.a_image_bounded
      hLate.p_image_bounded hSeven hLate.a_tail_reverse
      hClosing.phase26.source_reverse_one
      hSix.phase18 h20Exact hSix.phase22 hSix.phase24
  have hESix : ((Q 17).drop 9).headD 0=6 := by
    have hlo := hSix.q17_head_low
    have hhi := hSix.q17_head_high
    omega
  have hFollowing : exitCarry (B.drop 9).tail.reverse 1=0 := by
    have hCases := hZero.heads.2.2.2.2
    rcases hCases with hSixCase | hSevenZero | hSevenOne | hEightZero | hEightOne
    · obtain ⟨hX,hSource,hY,hYPort,hBHead,hImage,hE⟩ := hSixCase
      omega
    · have hBad := hSevenZero.1
      omega
    · have hBad := hSevenOne.1
      omega
    · have hBad := hEightZero.1
      omega
    · have hBad := hEightOne.1
      omega
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hLate,hSix,hClosing,
    { q17_head_six := hESix
      b_following_reverse_zero := hFollowing }⟩

#print axioms closing_b537_original_six_head_feedback
end B537OriginalSixHeadFeedback
end UniformCapLeftTailDynamics
