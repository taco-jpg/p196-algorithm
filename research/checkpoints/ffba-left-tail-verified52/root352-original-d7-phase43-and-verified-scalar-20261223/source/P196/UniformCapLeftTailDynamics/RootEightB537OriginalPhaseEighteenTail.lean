import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB537OriginalHighThreeEntrance
import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroPhaseEighteen

/-! Expose the already-used original phase18 tail attachment without
a head6 restriction. The same original entrance supplies both literal
prefixes and the exact source port; the existing full cut is reused.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance B537LateZeroPhaseEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalPhaseEighteenTail

structure B537OriginalPhase18TailData (Q : Nat → List Nat) : Prop where
  source_bounded : bounded ((Q 17).drop 9)
  image_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1)
  target_bounded : bounded ((Q 19).drop 9)
  source_reverse_zero : exitCarry ((Q 17).drop 9).reverse 1=0
  scan : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1) 1 0
    (exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1).reverse 0)
    2=(Q 19).drop 9++[4]

theorem b537_original_phase18_tail_of_entrance
    (Q : Nat → List Nat) (B R29 : List Nat)
    (hEntrance : B537OriginalPhase24Result Q B R29) :
    B537OriginalPhase18TailData Q := by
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
  exact ⟨hETail,hEImageTail,hSTail,hEr,h18Tail⟩

#print axioms b537_original_phase18_tail_of_entrance
end B537OriginalPhaseEighteenTail
end UniformCapLeftTailDynamics
