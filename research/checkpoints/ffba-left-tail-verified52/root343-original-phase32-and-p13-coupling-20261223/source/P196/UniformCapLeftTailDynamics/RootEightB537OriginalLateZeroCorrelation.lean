import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB537OriginalHighThreeEntrance
import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroCorrelation

/-! Attach the late0 phase20/22/24 correlation to the SAME original
B537 parent. The complete whole Q/B/n state, ReturningLeftCap,
Q29 entrance and B9 guard are retained. The exact pending phase24
entrance supplies both the original Q19 prefix and the Q25 cover.
No phase21 suffix port or later row equality is assumed.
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
open PhaseFifteenB537OriginalHighThreeEntrance B537LateZeroCorrelation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalLateZeroCorrelation

theorem closing_b537_original_late_zero_correlation
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25) := by
  obtain ⟨hWholeKeep,hEntrance⟩ :=
    closing_b537_original_phase24_entrance Q h B n R29 hWhole h29 hB9
  have hEntranceData := hEntrance
  rcases hEntranceData with ⟨hLate,hSameTrace,hBr,hEWord,hEr,hSWord⟩
  have hPairs :
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24LowPairs ∨
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24HighPairs := by
    rcases hLate.2 with ⟨_,hRows⟩ | ⟨_,hRows⟩
    · exact Or.inl hRows
    · exact Or.inr hRows
  have hCover := original_phase24_pair_prefix_cover (Q 27) (Q 25) hPairs
  have h19Trace := hSameTrace.2.2.1
  have h18Trace := h19Trace.1
  have h20Trace := h19Trace.2.1
  rcases h18Trace with ⟨hGE,hRow18,hS,hSNe,h18,hRow20,hSForward,hSReverse,hEnds⟩
  rcases h20Trace with
    ⟨hGS,hRow20Keep,hA,h20,h22Word,hAForward,hAReverse,hGA,h22,hANe,hHeads⟩
  have hGAactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22Word] using hGA
  have h20Raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0)
      8=Q 21++[16] := by
    simpa only [phase20Prefix,paddedScan,Nat.zero_add] using h20
  have h22Raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1)
      4=10::Q 23 := by
    simpa only [phase22Prefix,paddedScan,h22Word] using h22
  have h24Trace := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  rcases h24Trace with ⟨hP,hRow23,hPForward,hPReverse,hPNe,h24Word,hGP,h24,hRest⟩
  have hGPactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24Word] using hGP
  have h24Raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0)
      2=Q 25++[4] := by
    simpa only [phase24Prefix,paddedScan,h24Word] using h24
  exact ⟨hWholeKeep,hEntrance,
    b537_zero_late_correlation (Q 19) (Q 21) (Q 23) (Q 25)
      hS hA hP hGS hGAactual hGPactual hSWord h20Raw h22Raw h24Raw hCover⟩

#print axioms closing_b537_original_late_zero_correlation
end B537OriginalLateZeroCorrelation
end UniformCapLeftTailDynamics
