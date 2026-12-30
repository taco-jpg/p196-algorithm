import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSixHeadLateClosing
import P196.UniformCapLeftTailDynamics.RootEightB537SecondLatePhaseTwentySix

/-! The second late correlation is incompatible with the SAME original
phase24/26/28 record and high-three target. The existing paired-prefix
cover and phase28 cut are reused; no inverse certificate is rerun.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open PhaseFifteenB537OriginalHighThreeEntrance
open B537LateZeroPrefixAlgebra B537LateZeroCorrelation
open B537LateZeroPhaseTwentySixTwentyEight B537OriginalSixHeadLateClosing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537SecondLatePhaseTwentySix
namespace B537OriginalSecondLateExclusion

theorem b537_original_second_late_impossible
    (Q : Nat → List Nat) (B R29 : List Nat)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hEntrance : B537OriginalPhase24Result Q B R29)
    (hLate : B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25))
    (hPort : exitCarry ((Q 19).drop 9).reverse 0=1) : False := by
  rcases hLate.correlations with hFirst|hSecond
  · have hZero := hFirst.1
    omega
  · obtain ⟨hSOne,hPPositive,hPPrefix,hXPrefix,h22Tail,h24Tail⟩ := hSecond
    have hX8 : (Q 25).take 8=[7,12,12,9,5,2,1,8] := by
      simpa only [b537ZeroXPrefix] using hXPrefix
    have hSelected : (Q 27).take 8=b537ZeroTPrefix ∧
        exitCarry (Q 28).reverse 1=1 := by
      rcases hEntrance.1.2 with hLow|hHigh
      · simp [highThreePhase24LowPairs,hX8] at hLow
      · refine ⟨?_,hHigh.1⟩
        simpa [highThreePhase24HighPairs,hX8,b537ZeroTPrefix] using hHigh.2
    have hEarlier := hEntrance.1.1
    rcases hEarlier.1 with
      ⟨hP,hRow23,hPForward,hPReverse,hPNe,hRow24,hG24,h24,
        hX,hXForward,hXReverse,hRow26,hG26,hG26Reverse,h26,hRest23⟩
    rcases hEarlier.2.1 with
      ⟨hY,hRow27,hYForward,hYReverse,hRow28,hG28,h28,hQ29,
        hRow30,hQ29Forward,hQ29Reverse,hG30,h30,hQ29Ne,hQ29Heads⟩
    have hImage26 : bounded (aligned (Q 25) 0 0) := by
      simpa only [hRow26] using hG26
    have hRaw26 : paddedScan (aligned (Q 25) 0 0) 0 0 0 8=Q 27++[16] := by
      simpa only [phase26Prefix,paddedScan,hRow26] using h26
    have hImage28 : bounded (aligned (Q 27) 1 1) := by
      simpa only [hRow28] using hG28
    have hRaw28 : paddedScan (aligned (Q 27) 1 1) 0 1
        (7+exitCarry (aligned (Q 27) 1 1).reverse 1) 4=
        ([10,6,5,4,5,6,6,12]++R29)++[10] := by
      simpa only [phase28Prefix,paddedScan,hRow28,h29,highThreeTargetPrefix]
        using h28
    obtain ⟨hXTail,hXImage,hYTail,hXTailReverse,h26Tail⟩ :=
      b537_second_phase26_complete_residual (Q 25) (Q 27)
        hX hY hImage26 hXPrefix hSelected.1 hRaw26
    have hCut28 := b537_first_phase28_complete_residual (Q 27) R29
      hY hImage28 hSelected.1 hRaw28
    have hState7 : Terminal16State ((Q 25).drop 8++[4,10]) 7 := by
      have hh := padded_terminal16_state
        (aligned ((Q 23).drop 8) 0 1) ((Q 25).drop 8++[4]) 1 0
        (6+exitCarry (aligned ((Q 23).drop 8) 0 1).reverse 0) 2 7
        hLate.p_image_bounded (by decide) (by decide) (by decide)
        (by omega) h24Tail.symm
      simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
        using hh
    exact terminal_seven_low_zero_base_six_impossible
      ((Q 25).drop 8) [4,10] ((Q 27).drop 8)
      hState7 hXTailReverse hCut28.source_reverse_zero h26Tail

#print axioms b537_original_second_late_impossible
end B537OriginalSecondLateExclusion
end UniformCapLeftTailDynamics
