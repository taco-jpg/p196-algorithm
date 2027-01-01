import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix
import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftPhase

/-! A shared phase12 word is retained through the genuine phase13 guard.
The whole phase13 word has its actual inlet0 exit zero in both directions. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase12_two_fourteen_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    bounded U ∧ Q 13=V ∧ bounded V ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 := by
  have h12 := h 12 (by decide)
  change Accept (leftFrame (tableFrame 12) 0 2 4)
    (Q 12++[2,2]) (Q 13++[4,4]) at h12
  rw [hrow12] at h12
  change Accept (leftFrame (tableFrame 12) 0 2 4)
    ((U++[2])++[2,2]) (Q 13++[4,4]) at h12
  have h12' : Accept (leftFrame (tableFrame 12) 0 2 4)
      (U++[2,2,2]) (Q 13++[4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h12
  have hU : bounded U := by
    intro x hx
    exact h12'.1 x (List.mem_append_left _ hx)
  have hrow13 := phase12_two_prefix U (Q 13) h12'
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  rw [hrow13] at h13
  have hV : bounded (phase12Prefix U) := by
    intro x hx
    exact h13.1 x (List.mem_append_left _ hx)
  obtain ⟨hrow14,hc,hr⟩ := phase13_four_prefix (phase12Prefix U) (Q 14) h13
  exact ⟨hU,hrow13,hV,hc,hr,hrow14⟩

#print axioms returning_phase12_two_fourteen_prefix
end UniformCapLeftTailDynamics
