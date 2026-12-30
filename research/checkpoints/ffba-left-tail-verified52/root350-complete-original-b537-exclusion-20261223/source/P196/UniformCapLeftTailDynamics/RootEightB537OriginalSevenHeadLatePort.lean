import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixRemainingCases
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalPhaseEighteenTail
import P196.UniformCapLeftTailDynamics.RootEightB537SevenHeadLatePort
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalLateZeroCorrelation

/-! The remaining original seven-seven branch ties its early Q11
following port to the complementary late Q19 reverse-zero port.
Both physical alternatives retain the SAME complete maps and
the original late prefix correlation.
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
namespace B537OriginalSevenHeadLatePort

def B537SevenHeadLateCases (Q : Nat → List Nat) (B : List Nat) : Prop :=
  (exitCarry ((Q 11).drop 10).tail.reverse 1=0 ∧
    ((Q 13).drop 10).headD 0=5 ∧
    exitCarry ((Q 13).drop 10).tail.reverse 0=0 ∧
    (B.drop 9).headD 0=1 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1=0 ∧
    ((Q 17).drop 9).headD 0=8+exitCarry (B.drop 9).tail.reverse 1 ∧
    exitCarry ((Q 19).drop 9).reverse 0=1 ∧
    9≤((Q 19).drop 9).headD 0 ∧ ((Q 19).drop 9).headD 0≤10 ∧
    exitCarry ((Q 23).drop 8).reverse 1=1 ∧
    (Q 23).take 8=b537ZeroPPrefix 7 ∧ (Q 25).take 8=b537ZeroXPrefix 8) ∨
  (exitCarry ((Q 11).drop 10).tail.reverse 1=1 ∧
    ((Q 13).drop 10).headD 0=6 ∧
    exitCarry ((Q 13).drop 10).tail.reverse 0=1 ∧
    (B.drop 9).headD 0=4 ∧ exitCarry (B.drop 9).tail.reverse 1=1 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1=1 ∧
    ((Q 17).drop 9).headD 0=6 ∧
    exitCarry ((Q 19).drop 9).reverse 0=0 ∧
    4≤((Q 19).drop 9).headD 0 ∧ ((Q 19).drop 9).headD 0≤7 ∧
    exitCarry ((Q 23).drop 8).reverse 1=0 ∧
    (Q 23).take 8=b537ZeroPPrefix 5 ∧ (Q 25).take 8=b537ZeroXPrefix 3)

structure B537SevenHeadLateData (Q : Nat → List Nat) (B : List Nat) : Prop where
  phase18 : B537OriginalPhase18TailData Q
  late : B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25)
  alternatives : B537SevenHeadLateCases Q B
  complementary_ports :
    exitCarry ((Q 11).drop 10).tail.reverse 1+
      exitCarry ((Q 19).drop 9).reverse 0=1

theorem closing_b537_raw_twenty_six_seven_head_late_ports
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
      B537SevenHeadLateData Q B := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,hPositive⟩ :=
    closing_b537_raw_twenty_six_seven_seven_positive_port
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hHead : ((Q 11).drop 10).headD 0=7 := hPositive.2.2
  have hLate :=
    (closing_b537_original_late_zero_correlation Q h B n R29 hWhole h29 hB9).2.2
  have h18 := b537_original_phase18_tail_of_entrance Q B R29 hPhase24
  have hBTail : bounded (B.drop 9).tail := fun x hx =>
    hZero.b_bounded x (List.mem_of_mem_tail hx)
  have hz : exitCarry (B.drop 9).tail.reverse 1≤1 :=
    exit_bound (B.drop 9).tail.reverse 1 (by decide)
      (fun x hx => hBTail x (List.mem_reverse.mp hx))
  have hCases : B537SevenHeadLateCases Q B := by
    have hHeads := hZero.heads.2.2.2.2
    rcases hHeads with hSix|hSevenZero|hSevenOne|hEightZero|hEightOne
    · have hBad := hSix.1
      omega
    · obtain ⟨hx,hs,hy,hv,hb,hm,he⟩ := hSevenZero
      have hR := phase18_eight_nine_phase20_positive_reverse
        ((Q 17).drop 9) ((Q 19).drop 9) ((Q 21).drop 9)
        h18.source_bounded h18.target_bounded hLate.a_tail_bounded
        h18.image_bounded hLate.s_image_bounded
        (by omega) (by omega) h18.source_reverse_zero hLate.a_tail_reverse
        h18.scan hLate.phase20
      rcases hLate.correlations with hFirst|hSecond
      · have hBad := hFirst.1
        have hGood := hR.1
        omega
      · obtain ⟨hr,hpr,hpp,hxp,h22,h24⟩ := hSecond
        exact Or.inl ⟨hs,hy,hv,hb,hm,he,hR.1,hR.2.1,hR.2.2,hpr,hpp,hxp⟩
    · obtain ⟨hx,hs,hy,hv,hb,hzOne,hm,he⟩ := hSevenOne
      have hR := low_zero_six_seven_phase18_source_zero
        ((Q 17).drop 9) ((Q 19).drop 9)
        h18.source_bounded h18.target_bounded h18.image_bounded
        (by omega) (by omega) h18.scan
      rcases hLate.correlations with hFirst|hSecond
      · obtain ⟨hr,hImage,hpr,hpp,hxp,h22,h24⟩ := hFirst
        exact Or.inr ⟨hs,hy,hv,hb,hzOne,hm,he,hR.2.2,hR.1,hR.2.1,hpr,hpp,hxp⟩
      · have hBad := hSecond.1
        have hGood := hR.2.2
        omega
    · have hBad := hEightZero.1
      omega
    · have hBad := hEightOne.1
      omega
  have hSum :
      exitCarry ((Q 11).drop 10).tail.reverse 1+
        exitCarry ((Q 19).drop 9).reverse 0=1 := by
    rcases hCases with
      ⟨hs,_,_,_,_,_,hr,_,_,_,_,_⟩ |
      ⟨hs,_,_,_,_,_,_,hr,_,_,_,_,_⟩ <;> omega
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
    hPositive,h18,hLate,hCases,hSum⟩

#print axioms closing_b537_raw_twenty_six_seven_head_late_ports
end B537OriginalSevenHeadLatePort
end UniformCapLeftTailDynamics
