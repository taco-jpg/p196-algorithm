import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneTerminalEdges
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical

/-! Correlated actual terminal cells at phases29 and31. The complete
phase27--31 and phase31--38 traces remain available to every caller.
No existential earlier witness is selected or replaced here. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseTwentyNineThirtyOneTerminalState (a b z c : Nat) : Prop :=
  (a=10 ∧ b=1 ∧ z=4 ∧ c=0) ∨
  (a=12 ∧ b=1 ∧ z=8 ∧ c=1) ∨
  (a=15 ∧ b=0 ∧ z=4 ∧ c=0) ∨
  (a=17 ∧ b=0 ∧ z=8 ∧ c=1)

/-- All four coordinates are drawn from the original Q29 and Q31.
The full terminal16 and consumed6 equations are supplied by these traces. -/
theorem phase29_thirty_three_terminal_states
    (Q : Nat → List Nat)
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h31 : PhaseThirtyOneThirtyEightTrace Q) :
    Q 29≠[] ∧ Q 31≠[] ∧
      PhaseTwentyNineThirtyOneTerminalState
        ((Q 29).getLastD 0) (exitCarry (Q 29).dropLast 0)
        ((Q 31).getLastD 0) (exitCarry (Q 31).dropLast 0) := by
  have ht31 := h31
  rcases ht31 with ⟨h31b,hc31,_,hrow32,h32b,hm32,_⟩
  obtain ⟨hne31,hlast31⟩ := phase32_sixteen_terminal_pullback
    (Q 31) (Q 32) (Q 33) h31b h32b hc31 hrow32 hm32
  have hlast : (Q 31).getLastD 0=4 ∨ (Q 31).getLastD 0=8 := by
    rcases hlast31 with h4|h8
    · exact Or.inl h4.1
    · exact Or.inr h8.1
  have ht27 := h27
  rcases ht27 with ⟨_,_,_,_,_,_,_,h29b,hrow30,hc29,_,h30b,hm30,_⟩
  obtain ⟨hne29,hs⟩ := phase30_four_eight_terminal_pullback
    (Q 29) (Q 30) (Q 31) h29b h30b hc29 hrow30 hm30 hne31 hlast
  have hc4 : (Q 31).getLastD 0=4 → exitCarry (Q 31).dropLast 0=0 := by
    intro hz
    rcases hlast31 with h4|h8
    · exact h4.2
    · omega
  have hc8 : (Q 31).getLastD 0=8 → exitCarry (Q 31).dropLast 0=1 := by
    intro hz
    rcases hlast31 with h4|h8
    · omega
    · exact h8.2
  refine ⟨hne29,hne31,?_⟩
  rcases hs with ⟨ha,hb,hz⟩|⟨ha,hb,hz⟩|⟨ha,hb,hz⟩|⟨ha,hb,hz⟩
  · exact Or.inl ⟨ha,hb,hz,hc4 hz⟩
  · exact Or.inr (Or.inl ⟨ha,hb,hz,hc8 hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha,hb,hz,hc4 hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,hb,hz,hc8 hz⟩))

theorem returning_phase29_thirty_three_terminal_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ Q 29≠[] ∧ Q 31≠[] ∧
      PhaseTwentyNineThirtyOneTerminalState
        ((Q 29).getLastD 0) (exitCarry (Q 29).dropLast 0)
        ((Q 31).getLastD 0) (exitCarry (Q 31).dropLast 0) := by
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have h31 := returning_phase31_thirty_eight_trace Q h
  exact ⟨h27,h31,phase29_thirty_three_terminal_states Q h27 h31⟩

#print axioms phase29_thirty_three_terminal_states
#print axioms returning_phase29_thirty_three_terminal_states
end UniformCapLeftTailDynamics
