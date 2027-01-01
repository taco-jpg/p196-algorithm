import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTenFourteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningSixthProjection

/-! Apply the shared phase10/11 maps to ONE ReturningLeftCap. Both
terminal alternatives remain available to their separate callers. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase10_five_or_fourteen_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let S := phase10Prefix R z
    bounded R ∧ Q 11=S++[10] ∧ bounded S ∧
      exitCarry S.reverse 1=1 ∧
      Q 12=aligned S 1 1++[1+exitCarry S 1] := by
  let S := phase10Prefix R z
  have h10 := h 10 (by decide)
  change Accept (leftFrame (tableFrame 10) 1 5 10)
    (Q 10++[14,14]) (Q 11++[10,10]) at h10
  rw [hrow10] at h10
  have h10cap : Accept (leftFrame (tableFrame 10) 1 5 10)
      (R++[z,14,14,14]) (Q 11++[10,10]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h10
  have hRb : bounded R := by
    intro x hx
    exact h10cap.1 x (List.mem_append_left _ hx)
  have hrow11 := phase10_five_or_fourteen_prefix R (Q 11) z hz h10cap
  change Q 11=S++[10] at hrow11
  have h11 := h 11 (by decide)
  change Accept (leftFrame (tableFrame 11) 1 1 2)
    (Q 11++[10,10]) (Q 12++[2,2]) at h11
  rw [hrow11] at h11
  have h11cap : Accept (leftFrame (tableFrame 11) 1 1 2)
      (S++[10,10,10]) (Q 12++[2,2]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h11
  have hSb : bounded S := by
    intro x hx
    exact h11cap.1 x (List.mem_append_left _ hx)
  have hnext := phase11_ten_prefix S (Q 12) h11cap
  exact ⟨hRb,hrow11,hSb,hnext.2,hnext.1⟩

#print axioms returning_phase10_five_or_fourteen_prefix
end UniformCapLeftTailDynamics
