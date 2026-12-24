import P196.UniformCapLeftTailDynamics.OpeningElevenPorts
import P196.UniformCapLeftTailDynamics.PhaseSixZeroPrefixPort
import P196.UniformCapLeftTailDynamics.OpeningSixthContinuation

/-! A full-word prefix-carry contradiction eliminates the actual phase-four
third-eleven branch. Source and target bounds come from their own actual edges. -/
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

theorem returning_phase4_eleven_false
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (n v : Nat)
    (hrow : Q 4=P++[n,v,11,9,5]) (hv : v=7 ∨ v=16) : False := by
  obtain ⟨P6,P7,hs6,hin6,hs7,hin7⟩ :=
    returning_phase4_eleven_incompatible_ports Q h P n v hrow hv
  have h6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6
  rw [hs6,hs7] at h6
  have h7 := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  rw [hs7] at h7
  have hb7 : ∀ x ∈ P7, x≤18 := by
    intro x hx
    exact h7.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hz := phase6_one_source_zero_target_port P6 P7 hin6 hb7
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h6)
  omega

/-- No width bound is inferred from a missing coefficient. The explicit
width-five premise supplies the actual fifth cell in phase four. -/
theorem returning_phase4_third_eleven_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hz4 : tail1 (Q 4)=9) (hx4 : tail0 (Q 4)=5) :
    tail2 (Q 4)≠11 := by
  intro hw4
  have hv := (returning_phase4_inward_domain Q h hw hz4 hx4
    (by omega) (by omega)).2.1 hw4
  have hwQ4 : 5≤(Q 4).length := by
    rw [returning_left_constant_width 0 Q h 4 (by decide)]
    exact hw
  have hs := split_five (Q 4) hwQ4
  rw [hw4,hz4,hx4] at hs
  exact returning_phase4_eleven_false Q h
    (prefix5 (Q 4)) (tail4 (Q 4)) (tail3 (Q 4)) hs hv

#print axioms returning_phase4_eleven_false
#print axioms returning_phase4_third_eleven_excluded
end UniformCapLeftTailDynamics
