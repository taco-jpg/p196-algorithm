import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNineSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! The complete phase7 parent is retained before the same residual-carry cases.
A strict prefix leaves terminal4 in the same V; a full prefix leaves [].
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSevenNineSameWordPredecessor
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenResidualCarryCompatibility

abbrev PhaseSevenResidualCarryState
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseSevenNinePredecessorPrefix Q B n ∧
    ∃ U V a A, V=U++[4] ∧ Q 7=8::U ∧ Q 6=a::A ∧
      bounded V ∧ exitCarry V 0=0 ∧ exitCarry V.reverse 0=1 ∧
      exitCarry V.reverse 1=1 ∧ Terminal16State (V++[10]) 7 ∧
      n≤V.length ∧ (V.take n).length=n ∧ TerminalFourDropReverseCases V n

theorem phase7_parent_residual_carry_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseSevenNinePredecessorPrefix Q B n) :
    PhaseSevenResidualCarryState Q B n := by
  have hData := hParent.2
  rcases hData with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hVOne : exitCarry V.reverse 1=1 := by
    simpa only [hVword,hUr] using (terminal_four_reverse_ports U).2
  have hn : n≤V.length := by
    rw [←hTakeV]
    exact List.length_take_le' n V
  have hCases := terminal_four_drop_reverse_cases U V n hVword hn
  exact ⟨hParent,U,V,a,A,hVword,h7,h6,hV,hVf,hVr,hVOne,hStateV,
    hn,hTakeV,hCases⟩

#print axioms UniformCapLeftTailDynamics.PhaseSevenResidualCarryCompatibility.phase7_parent_residual_carry_compatibility
end PhaseSevenResidualCarryCompatibility
end UniformCapLeftTailDynamics
