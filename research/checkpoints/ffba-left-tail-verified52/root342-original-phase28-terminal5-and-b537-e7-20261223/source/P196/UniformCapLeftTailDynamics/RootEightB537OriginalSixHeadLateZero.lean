import P196.UniformCapLeftTailDynamics.RootEightB537OriginalLateZeroCorrelation
import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroPhaseEighteen
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport

/-! The original Q11 residual head6 forces the late0 first
correlation. The SAME complete phase18 map gives a Q19 residual
head between4 and7, hence its original reverse0 port is zero.
All original whole, entrance, endpoint, three-map and late records
remain. This is conditional on the actual original Q11 head6,
already supplied by the retained raw26 zero-nine branch.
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
namespace B537OriginalSixHeadLateZero

structure B537SixHeadLateData (Q : Nat → List Nat) : Prop where
  q17_head_low : 6≤((Q 17).drop 9).headD 0
  q17_head_high : ((Q 17).drop 9).headD 0≤7
  q17_tail_bounded : bounded ((Q 17).drop 9)
  q17_image_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1)
  q19_tail_bounded : bounded ((Q 19).drop 9)
  phase18 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1) 1 0
    (exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1).reverse 0)
    2=(Q 19).drop 9++[4]
  q19_head_low : 4≤((Q 19).drop 9).headD 0
  q19_head_high : ((Q 19).drop 9).headD 0≤7
  q19_reverse_zero : exitCarry ((Q 19).drop 9).reverse 0=0
  phase22_image_one : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 21).drop 9) 1 1).reverse 1=1
  q23_tail_reverse_zero : exitCarry ((Q 23).drop 8).reverse 1=0
  q23_prefix : (Q 23).take 8=b537ZeroPPrefix 5
  q25_prefix : (Q 25).take 8=b537ZeroXPrefix 3
  phase22 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 21).drop 9) 1 1)
    1 1 0 4=(Q 23).drop 8
  phase24 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 23).drop 8) 0 1) 1 0
    (1+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 23).drop 8) 0 1).reverse 0)
    2=(Q 25).drop 8++[4]

theorem closing_b537_original_six_head_late_zero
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
      B537SixHeadLateData Q := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero⟩ :=
    closing_b537_original_zero_three_map_transport Q h B n R29 hWhole h29 hB9
  have hLateData :=
    (closing_b537_original_late_zero_correlation Q h B n R29 hWhole h29 hB9).2.2
  have hBTail : bounded (B.drop 9).tail := fun z hz =>
    hZero.b_bounded z (List.mem_of_mem_tail hz)
  have hz : exitCarry (B.drop 9).tail.reverse 1≤1 :=
    exit_bound (B.drop 9).tail.reverse 1 (by decide)
      (fun z hmem => hBTail z (List.mem_reverse.mp hmem))
  have hCases := hZero.heads.2.2.2.2
  have hEHeads : 6≤((Q 17).drop 9).headD 0 ∧
      ((Q 17).drop 9).headD 0≤7 := by
    rcases hCases with hSix | hSevenZero | hSevenOne | hEightZero | hEightOne
    · obtain ⟨hX,hSource,hY,hYPort,hBHead,hImage,hE⟩ := hSix
      omega
    · have hBad := hSevenZero.1
      omega
    · have hBad := hSevenOne.1
      omega
    · have hBad := hEightZero.1
      omega
    · have hBad := hEightOne.1
      omega
  have hEntranceData := hEntrance
  rcases hEntranceData with ⟨hEarlier,hSameTrace,hBr,hEWord,hEr,hSWord⟩
  have h16Trace := hSameTrace.2.1
  rcases h16Trace with
    ⟨hB,hBNe,hRow15,hBForward,hBReverse,hD,hRow16,h17,hE,
      hRow18,hEForward,hEReverse,hELast,hEDropLast,hBLast⟩
  have h19Trace := hSameTrace.2.2.1
  have h18Trace := h19Trace.1
  rcases h18Trace with
    ⟨hGE,h18Row,hS,hSNe,h18,h20Row,hSForward,hSReverse,hEnds⟩
  have hEactual : bounded (Q 17) := by
    simpa only [h17] using hE
  have hGEactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [←h17] using hGE
  have h18Raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) 0 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0)
      2=Q 19++[4] := by
    simpa only [phase18Prefix,paddedScan,←h17] using h18
  obtain ⟨hETail,hEImageTail,hSTail,h18Tail⟩ :=
    b537_zero_phase18_residual (Q 17) (Q 19)
      hEactual hS hGEactual hEWord hEr hSWord h18Raw
  have hSHeads := low_zero_six_seven_phase18_source_zero
    ((Q 17).drop 9) ((Q 19).drop 9)
    hETail hSTail hEImageTail hEHeads.1 hEHeads.2 h18Tail
  have hNew : B537SixHeadLateData Q := by
    rcases hLateData.correlations with hFirst | hSecond
    · obtain ⟨hSZero,hImageOne,hPZero,hPPrefix,hXPrefix,h22,h24⟩ := hFirst
      exact
        { q17_head_low := hEHeads.1
          q17_head_high := hEHeads.2
          q17_tail_bounded := hETail
          q17_image_bounded := hEImageTail
          q19_tail_bounded := hSTail
          phase18 := h18Tail
          q19_head_low := hSHeads.1
          q19_head_high := hSHeads.2.1
          q19_reverse_zero := hSHeads.2.2
          phase22_image_one := hImageOne
          q23_tail_reverse_zero := hPZero
          q23_prefix := hPPrefix
          q25_prefix := hXPrefix
          phase22 := h22
          phase24 := h24 }
    · have hBad := hSecond.1
      have hGood := hSHeads.2.2
      omega
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hLateData,hNew⟩

#print axioms closing_b537_original_six_head_late_zero
end B537OriginalSixHeadLateZero
end UniformCapLeftTailDynamics
