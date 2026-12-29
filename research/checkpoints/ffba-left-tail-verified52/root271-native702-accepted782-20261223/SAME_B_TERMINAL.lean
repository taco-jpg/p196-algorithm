import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualEarlyTrace
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The complete phase14 equality already ends in terminal16.
Use its literal phase38Scan witness, then peel the known output11.
The actual consumer retains the entire original SAME-B trace first.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenPrefix PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFourteenFifteenSameTailTerminalState

theorem phase14_same_tail_terminal16
    (U B : List Nat) (hU : bounded U)
    (hMap : phase14Prefix U=(11::B)++[16]) :
    Terminal16State B 4 := by
  have hWhole : Terminal16State (11::B) 7 := by
    refine ⟨U,0,7+exitCarry U.reverse 0,hU,by decide,?_,?_⟩
    · simp only [Nat.add_zero]
    · simpa only [PhaseFourteenPrefix.phase14Prefix,
        PhaseThirtyNinePrefixFilters.phase38Scan] using hMap.symm
  exact terminal16_normal_step B 7 11 hWhole (by decide) (by decide)

theorem phase15_trace_same_tail_terminal16
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B) :
    PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
      Terminal16State B 4 := by
  have hRow14 := (returning_phase13_actual_zero_ports Q h).1
  have hU : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) := by
    have hBound : bounded (Q 14) := by
      have hStep := h 14 (by decide)
      intro x hx
      exact hStep.1 x (List.mem_append_left _ hx)
    simpa only [hRow14] using hBound
  have hRow15 : Q 15=11::B := hTrace.2.1.2.2.1
  have hMap : phase14Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0)=
      (11::B)++[16] := by
    simpa only [hRow15] using hTrace.1.2.2.2.1
  exact ⟨hTrace,phase14_same_tail_terminal16
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0) B hU hMap⟩

#print axioms phase14_same_tail_terminal16
#print axioms phase15_trace_same_tail_terminal16
end PhaseFourteenFifteenSameTailTerminalState
end UniformCapLeftTailDynamics
