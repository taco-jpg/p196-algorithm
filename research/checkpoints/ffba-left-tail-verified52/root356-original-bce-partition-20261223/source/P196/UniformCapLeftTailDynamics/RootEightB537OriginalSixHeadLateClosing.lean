import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSixHeadLateZero
import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroPhaseTwentySixTwentyEight

/-! Bind the first B537 late0 correlation to its SAME original
phase26/28 maps. Existing paired-prefix membership supplies Q27;
no inverse table is rerun. The original ReturningLeftCap witness,
Q/B/n, Q29 entrance, endpoint and three-map data all remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open ClosingOpeningSameWordPredecessor
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537LateZeroPrefixAlgebra B537LateZeroCorrelation
open B537OriginalSixHeadLateZero B537LateZeroPhaseTwentySixTwentyEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSixHeadLateClosing

structure B537FirstLateClosingData (Q : Nat → List Nat) (R29 : List Nat) : Prop where
  q27_prefix : (Q 27).take 8=b537ZeroTPrefix
  phase28_image_reverse_one : exitCarry (Q 28).reverse 1=1
  q21_terminal : Terminal16State ((Q 21).drop 9++[16,16]) 6
  q23_terminal : Terminal16State ((Q 23).drop 8++[13]) 0
  q25_terminal : Terminal16State ((Q 25).drop 8++[4,10]) 2
  q25_tail_forward_zero : exitCarry ((Q 25).drop 8) 0=0
  q27_tail_forward_one : exitCarry ((Q 27).drop 8) 0=1
  q29_tail_bounded : bounded R29
  q29_tail_forward_one : exitCarry R29 1=1
  phase26 : FirstPhase26Data (Q 25) (Q 27)
  phase28 : FirstPhase28Data (Q 27) R29

theorem closing_b537_original_six_head_late_closing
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
      B537SixHeadLateData Q ∧ B537FirstLateClosingData Q R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hLate,hSix⟩ :=
    closing_b537_original_six_head_late_zero Q h B n R29
      hWhole h29 hB9 hHead
  have hX8 : (Q 25).take 8=[7,12,12,9,5,2,1,3] := by
    simpa only [b537ZeroXPrefix] using hSix.q25_prefix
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
  have hCut26 := b537_first_phase26_complete_residual (Q 25) (Q 27)
    hX hY hImage26 hSix.q25_prefix hSelected.1 hRaw26
  have hCut28 := b537_first_phase28_complete_residual (Q 27) R29
    hY hImage28 hSelected.1 hRaw28
  have h20Exact : paddedScan (aligned ((Q 19).drop 9) 0 0) 1 0
      (5+exitCarry (aligned ((Q 19).drop 9) 0 0).reverse 0) 8=
      (Q 21).drop 9++[16] := by
    simpa only [hSix.q19_reverse_zero,Nat.add_zero] using hLate.phase20
  have h21State : Terminal16State ((Q 21).drop 9++[16,16]) 6 := by
    have hh := padded_terminal16_state
      (aligned ((Q 19).drop 9) 0 0) ((Q 21).drop 9++[16]) 1 0
      (5+exitCarry (aligned ((Q 19).drop 9) 0 0).reverse 0) 8 6
      hLate.s_image_bounded (by decide) (by decide) (by decide)
      (by omega) h20Exact.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have h23State : Terminal16State ((Q 23).drop 8++[13]) 0 := by
    have hh := padded_terminal16_state
      (aligned ((Q 21).drop 9) 1 1) ((Q 23).drop 8) 1 1 0 4 0
      hLate.a_image_bounded (by decide) (by decide) (by decide)
      (by rw [hSix.phase22_image_one]) hSix.phase22.symm
    simpa only [Nat.reduceAdd] using hh
  have h25State : Terminal16State ((Q 25).drop 8++[4,10]) 2 := by
    have hh := padded_terminal16_state
      (aligned ((Q 23).drop 8) 0 1) ((Q 25).drop 8++[4]) 1 0
      (1+exitCarry (aligned ((Q 23).drop 8) 0 1).reverse 0) 2 2
      hLate.p_image_bounded (by decide) (by decide) (by decide)
      (by omega) hSix.phase24.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hXWord : Q 25=b537ZeroXPrefix 3++(Q 25).drop 8 := by
    simpa only [hSix.q25_prefix] using (List.take_append_drop 8 (Q 25)).symm
  have hYWord : Q 27=b537ZeroTPrefix++(Q 27).drop 8 := by
    simpa only [hSelected.1] using (List.take_append_drop 8 (Q 27)).symm
  have hXForwardTail : exitCarry ((Q 25).drop 8) 0=0 := by
    have hh := hXForward
    rw [hXWord,exit_append] at hh
    change exitCarry ((Q 25).drop 8) 0=0 at hh
    exact hh
  have hYForwardTail : exitCarry ((Q 27).drop 8) 0=1 := by
    have hh := hYForward
    rw [hYWord,exit_append] at hh
    change exitCarry ((Q 27).drop 8) 0=1 at hh
    exact hh
  have hRBound : bounded R29 := fun a ha => hQ29 a
    (by rw [h29]; exact List.mem_append.mpr (Or.inr ha))
  have hRForward : exitCarry R29 1=1 := by
    have hh := hQ29Forward
    rw [h29,exit_append] at hh
    change exitCarry R29 1=1 at hh
    exact hh
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hLate,hSix,
    { q27_prefix := hSelected.1
      phase28_image_reverse_one := hSelected.2
      q21_terminal := h21State
      q23_terminal := h23State
      q25_terminal := h25State
      q25_tail_forward_zero := hXForwardTail
      q27_tail_forward_one := hYForwardTail
      q29_tail_bounded := hRBound
      q29_tail_forward_one := hRForward
      phase26 := hCut26
      phase28 := hCut28 }⟩

#print axioms closing_b537_original_six_head_late_closing
end B537OriginalSixHeadLateClosing
end UniformCapLeftTailDynamics
