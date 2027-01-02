import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixPorts
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.PhaseSixNinePrefix

/-! The two ports refer to one full accepted phase-six transition.
The next row's own source guard supplies the actual target-prefix bound. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem returning_phase6_small_nine_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 5≤(Q 0).length) (P : List Nat) (z : Nat)
    (hz : z≤8) (hrow : Q 6=P++[9,z,2]) : False := by
  obtain ⟨hin,hout,hs7⟩ :=
    returning_phase6_nine_ports Q h hwidth P z hz hrow
  let R := prefix3 (Q 7)++[tail2 (Q 7)]
  change exitCarry R 0=1 at hout
  change Q 7=R++[z+10,z+2] at hs7
  have h6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6
  rw [hrow,hs7] at h6
  have h7 := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  rw [hs7] at h7
  have hR : ∀ x∈R, x≤18 := by
    intro x hx
    exact h7.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hzero := phase6_nine_zero_target_port P R z hz hin hR
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h6)
  omega

/-- The explicit width bound supplies every retained source coefficient.
This generic implication is applicable to the actual root-eight opening. -/
theorem returning_phase6_small_penultimate_third_ne_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 5≤(Q 0).length)
    (hz : tail1 (Q 6)≤8) (hx : tail0 (Q 6)=2) :
    tail2 (Q 6)≠9 := by
  intro hw
  have hQ6 : 3≤(Q 6).length := by
    rw [returning_left_constant_width 0 Q h 6 (by decide)]
    omega
  have hs := opening_split_three (Q 6) hQ6
  rw [hw,hx] at hs
  exact returning_phase6_small_nine_rejected Q h hwidth
    (prefix3 (Q 6)) (tail1 (Q 6)) hz hs

#print axioms returning_phase6_small_nine_rejected
#print axioms returning_phase6_small_penultimate_third_ne_nine
end UniformCapLeftTailDynamics
