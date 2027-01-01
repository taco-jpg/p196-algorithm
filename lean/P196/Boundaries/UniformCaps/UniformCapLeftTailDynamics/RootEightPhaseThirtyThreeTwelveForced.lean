import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenExclusion
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeNineExclusion

/-! The two established exclusions leave only phase33 head12.
The full original trace and its correlated earlier head states are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N76UniformCapAccounting
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase33_twelve_state
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      (Q 33).headD 0=12 ∧ exitCarry (Q 33).tail.reverse 1=1 ∧
      (Q 35).headD 0=7 ∧ exitCarry (Q 35).tail.reverse 1=0 := by
  obtain ⟨htrace,hstates⟩ := returning_phase33_nine_or_twelve_states Q h
  rcases hstates with h9|h12
  · exact False.elim
      (PhaseThirtyThreeNineExclusion.phase31_trace_phase33_head_ne_nine Q htrace h9.1)
  · exact ⟨htrace,h12⟩

/-- The earlier phase31 head and its actual reverse-tail outlet remain correlated. -/
theorem returning_phase31_four_eight_phase33_twelve
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      ((Q 33).headD 0=12 ∧ exitCarry (Q 33).tail.reverse 1=1 ∧
       (Q 35).headD 0=7 ∧ exitCarry (Q 35).tail.reverse 1=0) ∧
      Q 31≠[] ∧
      (((Q 31).headD 0=4 ∧ exitCarry (Q 31).tail.reverse 0=0) ∨
       ((Q 31).headD 0=8 ∧ exitCarry (Q 31).tail.reverse 0=1)) := by
  obtain ⟨htrace,h12⟩ := returning_phase33_twelve_state Q h
  have hfirst := phase31_thirty_eight_first_head_states Q htrace
    (phase31_thirty_eight_head_states Q htrace).1
  have htwo :
      ((Q 31).headD 0=4 ∧ exitCarry (Q 31).tail.reverse 0=0) ∨
      ((Q 31).headD 0=8 ∧ exitCarry (Q 31).tail.reverse 0=1) := by
    have hstate := hfirst.2
    rw [h12.1] at hstate
    simpa [PhaseThirtyOneHeadState] using hstate
  exact ⟨htrace,h12,hfirst.1,htwo⟩

#print axioms returning_phase33_twelve_state
#print axioms returning_phase31_four_eight_phase33_twelve
end UniformCapLeftTailDynamics
