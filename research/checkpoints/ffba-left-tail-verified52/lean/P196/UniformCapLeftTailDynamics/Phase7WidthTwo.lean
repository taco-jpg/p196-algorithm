import P196.UniformCapLeftTailDynamics.Pins

/-! Literal width-two rejection for the phase-seven suffix family.
The existing accepted-edge width law supplies the only length argument. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The actual raw window is [4,8,8,8,8]; the physical target-left border
requires [17,8,8,8,8]. The original acceptance checker rejects this edge. -/
theorem phase7_width_two_rejected :
    ¬ Accept (leftFrame (tableFrame 7) 0 4 8)
      [2,4,4,4] [8,8,8,8] := by
  intro h
  have hc : acceptB (leftFrame (tableFrame 7) 0 4 8)
      [2,4,4,4] [8,8,8,8] = false := by decide +kernel
  have hb := (acceptB_iff _ _ _).mpr h
  rw [hc] at hb
  contradiction

/-- An actual phase-seven edge with the prescribed two final cap cells
must have a third target-cap cell. No cap-width premise is added. -/
theorem phase7_target_prefix_ne_nil (P Q : List Nat)
    (h7 : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[2,4,4,4]) (Q++[8,8,8,8])) : Q ≠ [] := by
  intro hQ
  rw [hQ,List.nil_append] at h7
  have hs : leftCapStep 7 0 (P++[2,4]) [8,8] := by
    change Accept (leftFrame (tableFrame 7) 0 4 8)
      ((P++[2,4])++[4,4]) ([8,8]++[8,8])
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  have hw := left_cap_step_width 7 0 (P++[2,4]) [8,8] hs
  simp only [List.length_append,List.length_cons,List.length_nil] at hw
  have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
  rw [hP,List.nil_append] at h7
  exact phase7_width_two_rejected h7

#print axioms phase7_width_two_rejected
#print axioms phase7_target_prefix_ne_nil
end UniformCapLeftTailDynamics
