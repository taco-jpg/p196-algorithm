import P196.UniformCapLeftTailDynamics.OpeningCommonPhaseFour
import P196.UniformCapLeftTailDynamics.OpeningElevenObstruction

/-! The unchanged common-branch exclusion now uses the direct two-edge
phase-four reduction. The same returning family remains the only input. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem returning_phase2_common_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (n : Nat) (hrow : Q 2=P++[n,9,14,4,17]) : False := by
  have hw2 : 5≤(Q 2).length := by rw [hrow]; simp
  have hw : 5≤(Q 0).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)] at hw2
    exact hw2
  have hp := returning_phase2_common_phase4 Q h P n hrow
  exact (returning_phase4_third_eleven_excluded Q h hw hp.2.1 hp.2.2) hp.1

#print axioms returning_phase2_common_rejected
end UniformCapLeftTailDynamics
