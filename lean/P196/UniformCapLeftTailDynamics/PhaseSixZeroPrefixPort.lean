import P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix
import P196.UniformCapLeftTailDynamics.PhaseSixZeroPrefix

/-! The target-prefix bound is explicit and comes from the next actual edge. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem phase6_one_source_zero_target_port (P R : List Nat)
    (hin : exitCarry P 0=1) (hR : ∀ x ∈ R, x≤18)
    (h : Accept (leftFrame (tableFrame 6) 0 2 4)
      (P++[9,9,4,11,2,2]) ((R++[9,14,6])++[4,4])) :
    exitCarry R 0=0 := by
  let p := if exitCarry (P++[9,9,4,11,2,2]).reverse 0=0 then 1 else 2
  have he := phase6_zero_prefix_identity P (R++[9,14,6]) hin h
  change R++[9,14,6]=ShiftedZeroPrefix.word P p++[9,14,6] at he
  have hr : R=ShiftedZeroPrefix.word P p := List.append_cancel_right he
  have hp : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hb : ∀ x ∈ ShiftedZeroPrefix.word P p, x≤18 := by
    rw [←hr]
    exact hR
  rw [hr]
  exact ShiftedZeroPrefix.source_one_target_zero P p hp hin hb

#print axioms phase6_one_source_zero_target_port
end UniformCapLeftTailDynamics
