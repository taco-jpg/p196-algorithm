import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPenultimate
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPhysical

/-! The penultimate mask is applied to the SAME actual phase13 word V
and the SAME phase15 tail B retained by the full phase16--18 trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFourteenPenultimate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase13_zero_eighteen_penultimate
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V : List Nat) (hrow13 : Q 13=V)
    (hc : exitCarry V 0=0) (hr : exitCarry V.reverse 0=0)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0) :
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧ PenultimatePairs V B := by
  have hends := returning_phase13_zero_phase15_ends Q h V hrow13 hc hr hrow14
  obtain ⟨B,htrace⟩ := returning_phase15_ends_eighteen_trace Q h V hends
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hV : bounded V := by
    intro x hx
    apply h13.1 x
    rw [hrow13]
    exact List.mem_append_left _ hx
  have hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    intro x hx
    apply h14.1 x
    rw [hrow14]
    exact List.mem_append_left _ hx
  have ht := htrace
  rcases ht with ⟨_,_,h15,_,_,_,_,_,_,_,_,_,_,_,hBpairs⟩
  have hBlast : B.getLastD 0=12 ∨ B.getLastD 0=16 := by
    rcases hBpairs with h12|h16
    · exact Or.inl h12.1
    · exact Or.inr h16.1
  have hmap :
      phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=
        (11::B)++[16] := by
    simpa only [h15] using hends.2.2.2.1
  exact ⟨hends,B,htrace,
    phase14_penultimate_pairs V B hV hU hends.1 hends.2.2.1 hBlast hmap⟩

theorem returning_phase12_two_eighteen_penultimate
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧ PenultimatePairs V B := by
  have he := returning_phase12_two_phase15_ends Q h U hrow12
  rcases he with ⟨_,h13,_,hc,hr,h14,_⟩
  exact returning_phase13_zero_eighteen_penultimate Q h
    (phase12Prefix U) h13 hc hr h14

#print axioms returning_phase13_zero_eighteen_penultimate
#print axioms returning_phase12_two_eighteen_penultimate
end UniformCapLeftTailDynamics
