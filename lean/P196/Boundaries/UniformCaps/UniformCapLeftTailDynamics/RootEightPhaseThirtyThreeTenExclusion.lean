import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourNineDescent
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFortyFiveForced

/-! The same literal phase35 suffix has incompatible reverse carries
under the actual phase33 head10 premise. The original complete maps
are supplied by the two retained physical theorems. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N76UniformCapAccounting
open PhaseThirtyThreeTenFortyFiveForced PhaseThirtyFourNineDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase33_head_ne_ten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (Q 33).headD 0≠10 := by
  intro h10
  have hz : exitCarry (Q 35).tail.tail.reverse 1=0 :=
    (returning_phase33_ten_following_reverse_zero Q h h10).2.2
  have hforced : TenForcedTrace Q :=
    (returning_phase33_ten_forced_through_fortyfive Q h h10).2.2
  obtain ⟨W,S,hW,hWne,hS,hSne,h35,h37,hWone,hrest⟩ := hforced
  have ho : exitCarry (Q 35).tail.tail.reverse 1=1 := by
    simpa only [h35,List.tail_cons] using hWone
  exact Nat.zero_ne_one (hz.symm.trans ho)

/-- The complete prior trace remains available; only the now-excluded
head10 alternative is removed from its accepted three-row classification. -/
theorem returning_phase33_nine_or_twelve_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      (((Q 33).headD 0=9 ∧ exitCarry (Q 33).tail.reverse 1=1 ∧
        (Q 35).headD 0=2 ∧ exitCarry (Q 35).tail.reverse 1=1) ∨
       ((Q 33).headD 0=12 ∧ exitCarry (Q 33).tail.reverse 1=1 ∧
        (Q 35).headD 0=7 ∧ exitCarry (Q 35).tail.reverse 1=0)) := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  have hstates := (phase31_thirty_eight_head_states Q htrace).1
  rcases hstates with h9|h10|h12
  · exact ⟨htrace,Or.inl h9⟩
  · exact False.elim (returning_phase33_head_ne_ten Q h h10.1)
  · exact ⟨htrace,Or.inr h12⟩

#print axioms returning_phase33_head_ne_ten
#print axioms returning_phase33_nine_or_twelve_states
end UniformCapLeftTailDynamics
