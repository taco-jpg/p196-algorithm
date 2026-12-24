import P196.UniformCapLeftTailDynamics.OpeningNinePrefix
import P196.UniformCapAccounting.LeftPhase

/-! The unchanged actual-return carry statement now uses its first full
edge and the next source bound. The prior longer proof remains archived. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem returning_left_opening_nine_high_inlet_forces_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P R : List Nat)
    (hQ0 : Q 0=P++[9,0,6,6,2]) (hQ1 : Q 1=R++[6,12,8])
    (hroot : exitCarry P (tableFrame 0).lowIn=1) :
    exitCarry R.dropLast (tableFrame 1).lowIn=0 := by
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hQ0,hQ1] at h0
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hQ1] at h1
  have hR : ∀ x∈R, x≤18 := by
    intro x hx
    exact h1.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  change exitCarry P 1=1 at hroot
  change exitCarry R.dropLast 1=0
  exact phase0_high_nine_prefix_zero P R hroot hR
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)

#print axioms returning_left_opening_nine_high_inlet_forces_zero
end UniformCapLeftTailDynamics
