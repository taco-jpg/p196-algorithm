import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixHeadSix
import P196.UniformCapLeftTailDynamics.RootEightB537SecondZeroSixNextTwelve
import P196.UniformCapLeftTailDynamics.RootEightB537CFourNinePositivePorts
import P196.UniformCapLeftTailDynamics.RootEightB537LateFourSixFourTen

/-! Complete original raw26 exclusion through the forced head6,
SAME C=4,9,D, literal D++[4,10] state4 and original phase19 positive ports.
No phase7/phase5 prefix or extra carry premise is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537Q11ZeroTerminalTails B537Q11ZeroResidualSources
open B537OriginalPhaseEighteenTail B537LateZeroCorrelation
open B537OriginalSixHeadLateClosing B537OriginalFirstLateForced
open B537SevenFirstLateExclusion B537ZeroEightSmallLateExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open B537OriginalRawTwentySixHeadSix B537SecondZeroSixNextTwelve
open B537CFourNinePhaseNineteen B537CFourNinePositivePorts B537LateFourSixFourTen
namespace B537OriginalRawTwentySixExclusion

theorem closing_b537_original_raw_twenty_six_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) : False := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hSix⟩ :=
    closing_b537_original_raw_twenty_six_head_six
      Q h B n R29 hWhole h29 hB9 hPrefix
  obtain ⟨A,D,hSourceWord,hCWord,hA,hAImage,hAReverse,hD,hDReverse,
      hSourceState,hSourceMap⟩ :=
    b537_second_zero_six_next_twelve
      ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
      hZero.heads hZero.source_bounded hZero.q13_bounded
      hZero.phase12_image_bounded hZero.phase12_complete
      hSix.source_terminal_four hSix.source_head_six
  have hNineState : Terminal16State (9::(D++[4,10])) 5 := by
    simpa only [hCWord,List.tail_cons,List.cons_append,List.headD_cons,
      Nat.reduceAdd] using hZero.tail_terminal.1
  have hDState : Terminal16State (D++[4,10]) 4 :=
    terminal16_normal_step (D++[4,10]) 5 9 hNineState (by decide) (by decide)
  have hImage14 : bounded (aligned (4::9::D) 1 0) := by
    simpa only [hCWord] using hZero.phase14_image_bounded
  have h14 : paddedScan (aligned (4::9::D) 1 0) 0 0 0 8=B.drop 9++[16] := by
    simpa only [hCWord] using hZero.phase14_complete
  have hRHead : ((Q 19).drop 9).headD 0=4 :=
    b537_c_four_nine_phase19_head_four
      D (B.drop 9) ((Q 17).drop 9) ((Q 19).drop 9)
      hD hZero.b_bounded hSix.phase18.source_bounded hSix.phase18.target_bounded
      hImage14 hZero.phase16_image_bounded hSix.phase18.image_bounded
      hDReverse h14 hZero.phase16_complete hSix.phase18.scan
  have hLate := hSix.late
  have hClosing := hSix.closing
  have hPort := hSix.q19_reverse_zero
  rcases hLate.correlations with
    ⟨hPort0,hAImagePort,hPPort,hPPrefix,hXPrefix,h22,h24⟩ |
    ⟨hPort1,hPPort,hPPrefix,hXPrefix,h22,h24⟩
  · have h20 : paddedScan (aligned ((Q 19).drop 9) 0 0) 1 0
        (5+exitCarry (aligned ((Q 19).drop 9) 0 0).reverse 0) 8=
          (Q 21).drop 9++[16] := by
      simpa only [hPort,Nat.add_zero] using hLate.phase20
    obtain ⟨A0,B0,C0,D0,F0,hR4,hT6,hP4,hX10,hY7,
        hA0,hB0,hC0,hD0,hF0,hA0Image,hB0Image,hC0Image,hD0Image,
        hA0Reverse,hA0ImageReverse,hB0Reverse,hC0Reverse,
        h20Tail,h22Tail,h24Tail,h26Tail,hB0State,hC0State,hD0State,hF0State⟩ :=
      b537_late_four_six_four_ten_complete
        ((Q 19).drop 9) ((Q 21).drop 9) ((Q 23).drop 8)
        ((Q 25).drop 8) ((Q 27).drop 8)
        hLate.s_tail_bounded hLate.a_tail_bounded hLate.p_tail_bounded
        hClosing.phase26.source_bounded hClosing.phase26.target_bounded
        hLate.s_image_bounded hLate.a_image_bounded hLate.p_image_bounded
        hClosing.phase26.image_bounded hRHead hLate.a_tail_reverse
        hClosing.phase26.source_reverse_one hClosing.phase28.source_reverse_zero
        h20 h22 h24 hClosing.phase26.scan
    have h18 : paddedScan (aligned ((Q 17).drop 9) 0 1) 1 0
        (exitCarry (aligned ((Q 17).drop 9) 0 1).reverse 0) 2=
          (4::A0)++[4] := by
      simpa only [hR4] using hSix.phase18.scan
    exact b537_c_four_nine_positive_phase19_tail_impossible
      D (B.drop 9) ((Q 17).drop 9) A0
      hD hZero.b_bounded hSix.phase18.source_bounded hA0
      hImage14 hZero.phase16_image_bounded hSix.phase18.image_bounded hA0Image
      hDReverse hDState hA0Reverse hA0ImageReverse h14 hZero.phase16_complete h18
  · have hBad : (0 : Nat)=1 := hPort.symm.trans hPort1
    omega

#print axioms closing_b537_original_raw_twenty_six_impossible
end B537OriginalRawTwentySixExclusion
end UniformCapLeftTailDynamics
