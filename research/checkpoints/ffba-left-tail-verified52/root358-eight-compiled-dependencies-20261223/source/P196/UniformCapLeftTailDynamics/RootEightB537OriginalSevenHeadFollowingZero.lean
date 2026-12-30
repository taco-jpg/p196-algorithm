import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenHeadFirstLate
import P196.UniformCapLeftTailDynamics.RootEightB537SevenHeadPositiveFollowingExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537LateFourSixFourTen

/-! The original head7 source-port1 arm has phase17 following port0
and phase19 residual head4. The proof joins five complete SAME maps
to the original positive phase25 port; all prior records remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open ClosingOpeningSameWordPredecessor
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537LateZeroPrefixAlgebra B537LateZeroCorrelation
open B537OriginalLateZeroCorrelation B537LateZeroPhaseEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537OriginalRawTwentySixSevenSevenNext
open B537OriginalRawTwentySixRemainingCases B537OriginalPhaseEighteenTail
open B537SevenHeadLatePort B537RawTwentySixThirdCorrelatedPairs
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537OriginalSevenHeadLatePort B537OriginalFirstLateClosing
open B537OriginalSixHeadLateClosing
open B537OriginalSevenHeadFirstLate B537SevenHeadPositiveFollowingExclusion
open B537LateFourSixFourTen
namespace B537OriginalSevenHeadFollowingZero

structure B537SevenHeadFirstFollowingData
    (Q : Nat → List Nat) (B R29 : List Nat) : Prop where
  earlier : B537SevenHeadFirstLateData Q B R29
  first_following :
    exitCarry ((Q 11).drop 10).tail.reverse 1=1 →
      exitCarry ((Q 17).drop 9).tail.reverse 1=0 ∧
        ((Q 19).drop 9).headD 0=4 ∧
        B537FourSixFourTenData ((Q 19).drop 9) ((Q 21).drop 9)
          ((Q 23).drop 8) ((Q 25).drop 8) ((Q 27).drop 8)

theorem closing_b537_raw_twenty_six_seven_head_following_zero
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧ RawTwentySixSevenPositiveData Q ∧
      B537SevenHeadFirstFollowingData Q B R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
      hPositive,hFirstData⟩ :=
    closing_b537_raw_twenty_six_seven_head_first_late
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hFollowing :
      exitCarry ((Q 11).drop 10).tail.reverse 1=1 →
        exitCarry ((Q 17).drop 9).tail.reverse 1=0 ∧
          ((Q 19).drop 9).headD 0=4 ∧
          B537FourSixFourTenData ((Q 19).drop 9) ((Q 21).drop 9)
            ((Q 23).drop 8) ((Q 25).drop 8) ((Q 27).drop 8) := by
    intro hPort
    have hClosing := hFirstData.first_closing hPort
    have hPorts := hFirstData.head_ports
    have hLate := hPorts.late
    rcases hPorts.alternatives with hZeroArm|hOneArm
    · have hBad := hZeroArm.1
      omega
    · obtain ⟨hs,hy,hv,hb,hzOne,hm,he,hr,hRLo,hRHi,hPPort,hPPrefix,hXPrefix⟩ :=
        hOneArm
      rcases hLate.correlations with hFirst|hSecond
      · obtain ⟨hSZero,hImageOne,hPZero,hPFirst,hXFirst,h22Tail,h24Tail⟩ := hFirst
        have h20Exact : paddedScan
            (aligned ((Q 19).drop 9) 0 0) 1 0
            (5+exitCarry (aligned ((Q 19).drop 9) 0 0).reverse 0) 8=
            (Q 21).drop 9++[16] := by
          simpa only [hSZero,Nat.add_zero] using hLate.phase20
        have hETail : bounded ((Q 17).drop 9).tail := fun x hx =>
          hPorts.phase18.source_bounded x (List.mem_of_mem_tail hx)
        have hBit : exitCarry ((Q 17).drop 9).tail.reverse 1≤1 :=
          exit_bound ((Q 17).drop 9).tail.reverse 1 (by decide)
            (fun x hx => hETail x (List.mem_reverse.mp hx))
        have hFollowingZero : exitCarry ((Q 17).drop 9).tail.reverse 1=0 := by
          by_cases hZeroPort : exitCarry ((Q 17).drop 9).tail.reverse 1=0
          · exact hZeroPort
          · have hOnePort : exitCarry ((Q 17).drop 9).tail.reverse 1=1 := by omega
            exact False.elim (b537_seven_head_positive_following_impossible
              (B.drop 9) ((Q 17).drop 9) ((Q 19).drop 9)
              ((Q 21).drop 9) ((Q 23).drop 8) ((Q 25).drop 8)
              hZero.b_bounded hPorts.phase18.source_bounded hLate.s_tail_bounded
              hLate.a_tail_bounded hLate.p_tail_bounded hClosing.phase26.source_bounded
              hZero.phase16_image_bounded hPorts.phase18.image_bounded
              hLate.s_image_bounded hLate.p_image_bounded
              hb hzOne he hOnePort hClosing.phase26.source_reverse_one
              hZero.phase16_complete hPorts.phase18.scan h20Exact h22Tail h24Tail)
        have hHeadFour := b537_phase18_six_zero_following_head_four
          ((Q 17).drop 9) ((Q 19).drop 9)
          hPorts.phase18.image_bounded he hFollowingZero hPorts.phase18.scan
        have hCoupled := b537_late_four_six_four_ten_complete
          ((Q 19).drop 9) ((Q 21).drop 9) ((Q 23).drop 8)
          ((Q 25).drop 8) ((Q 27).drop 8)
          hLate.s_tail_bounded hLate.a_tail_bounded hLate.p_tail_bounded
          hClosing.phase26.source_bounded hClosing.phase26.target_bounded
          hLate.s_image_bounded hLate.a_image_bounded hLate.p_image_bounded
          hClosing.phase26.image_bounded hHeadFour hLate.a_tail_reverse
          hClosing.phase26.source_reverse_one hClosing.phase28.source_reverse_zero
          h20Exact h22Tail h24Tail hClosing.phase26.scan
        exact ⟨hFollowingZero,hHeadFour,hCoupled⟩
      · have hBad := hSecond.1
        omega
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
    hPositive,hFirstData,hFollowing⟩

#print axioms closing_b537_raw_twenty_six_seven_head_following_zero
end B537OriginalSevenHeadFollowingZero
end UniformCapLeftTailDynamics
