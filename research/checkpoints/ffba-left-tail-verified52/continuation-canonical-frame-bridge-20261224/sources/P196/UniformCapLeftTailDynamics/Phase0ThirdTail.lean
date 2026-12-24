import P196.UniformCapLeftTailDynamics.Pins
import P196.UniformCapLeftTailDynamics.ThirdTail

/-! A local obstruction for the newly retained coherent triple trace.
The physical phase-zero third target forces an actual fourth source to
zero. The missing-fourth case is rejected by the original full checker.
No bounded whole-cap search or cap-period equality is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The actual fourth coefficient at phase zero must vanish when the
displayed three source and target coefficients occur in a full edge. -/
theorem phase0_fourth_zero (P Z : List Nat) (v : Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[v,6,6,2,2,2]) (Z++[6,12,8,4,4])) : v=0 := by
  have hf : Shape (tableFrame 0) := table_shape 0 (by decide)
  have hv : v≤18 := h.1 v (by simp)
  have hp : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have hk := exit_bound P (tableFrame 0).lowIn hf.lowIn hp
  have hr : ∀ a, a≤1 → (2+a)/10=0 := by
    intro a ha
    omega
  have hs := N76UniformLeftTemporal.accepted_left_third_tail
    (tableFrame 0) true false P Z 2 0 2 v 6 6 2 6 12 8
    hf (by decide) hr (by decide)
    (by decide +kernel) (by decide +kernel) h
  change 6=(6+(v+exitCarry P (tableFrame 0).lowIn)/10)%10+v%10 at hs
  have hfinite : ∀ x : Fin 19, ∀ a : Fin 2,
      6=(6+(x.val+a.val)/10)%10+x.val%10 → x.val=0 := by decide +kernel
  exact hfinite ⟨v,by omega⟩ ⟨exitCarry P (tableFrame 0).lowIn,by omega⟩ hs

/-- With exactly three free cap cells, the full physical raw window is
[10,12,8,4,4,4], whereas the target demands [6,12,8,4,4,4]. -/
theorem phase0_width_three_rejected :
    ¬ Accept (leftFrame (tableFrame 0) 0 2 4)
      [6,6,2,2,2] [6,12,8,4,4] := by
  intro h
  have hc : acceptB (leftFrame (tableFrame 0) 0 2 4)
      [6,6,2,2,2] [6,12,8,4,4] = false := by decide +kernel
  have hb := (acceptB_iff _ _ _).mpr h
  rw [hc] at hb
  contradiction

/-- Width preservation turns the literal width-three rejection into a
nonempty source-prefix conclusion, without an added width assumption. -/
theorem phase0_source_prefix_ne_nil (P Z : List Nat)
    (h0 : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[6,6,2,2,2]) (Z++[6,12,8,4,4])) : P≠[] := by
  intro hP
  rw [hP,List.nil_append] at h0
  have hs : leftCapStep 0 0 [6,6,2] (Z++[6,12,8]) := by
    change Accept (leftFrame (tableFrame 0) 0 2 4)
      ([6,6,2]++[2,2]) ((Z++[6,12,8])++[4,4])
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0
  have hw := left_cap_step_width 0 0 [6,6,2] (Z++[6,12,8]) hs
  simp only [List.length_append,List.length_cons,List.length_nil] at hw
  have hZ : Z=[] := List.length_eq_zero_iff.mp (by omega)
  rw [hZ,List.nil_append] at h0
  exact phase0_width_three_rejected h0

#print axioms phase0_fourth_zero
#print axioms phase0_width_three_rejected
#print axioms phase0_source_prefix_ne_nil
end UniformCapLeftTailDynamics
