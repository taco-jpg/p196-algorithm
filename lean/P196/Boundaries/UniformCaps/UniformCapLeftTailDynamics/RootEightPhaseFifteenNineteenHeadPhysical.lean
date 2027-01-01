import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadCoupling
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTailHead
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical

/-! Retain the original Q and every complete physical trace while
joining the phase14 bound to the actual phase15/17/19 head relation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseFifteenNineteenHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseFifteenNineteenHeadTrace
    (Q : Nat → List Nat) (V B : List Nat) : Prop :=
  let E := phase16Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
  let U := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  PhaseFourteenEnds Q V ∧ PhaseSixteenEighteenTrace Q B ∧
    PhaseNineteenHeadTrace Q U ∧
    PhaseFifteenNineteenHeadState ((Q 19).headD 0) ((Q 17).headD 0)
      (exitCarry (Q 17).tail.reverse 1) (B.headD 0)
      (exitCarry B.tail.reverse 1) ∧
    (B.headD 0=14 → V.headD 0=2)

theorem returning_phase15_trace_head_coupling
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hends : PhaseFourteenEnds Q V)
    (htrace : PhaseSixteenEighteenTrace Q B) :
    PhaseFifteenNineteenHeadTrace Q V B := by
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let E := phase16Prefix D
  let U := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  have hbound := returning_phase15_trace_tail_head_bound
    Q h V B hrow14 hends htrace
  have ht := htrace
  rcases ht with ⟨hB,hBne,_,_,hBr,hD,_,h17,hE,h18,_,hrE,_,_,_⟩
  have h19 := returning_phase18_twenty_three_head Q h U h18
  have ht19 := h19
  rcases ht19 with ⟨h18trace,_,hheads⟩
  rcases h18trace with ⟨hU,_,hA,_,hmap,_,_,hrA,_⟩
  have hs : (Q 19).headD 0=11 ∨ (Q 19).headD 0=13 := by
    rcases hheads with ⟨h11,_,_⟩|⟨h13,_,_⟩
    · exact Or.inl h11
    · exact Or.inr h13
  have hp := phase15_nineteen_heads B D E U (Q 19) hB hBne hD hE hU hA
    hBr rfl rfl hrE rfl hmap hrA hbound.2.1 hs
  have hjoined :
      PhaseFifteenNineteenHeadState ((Q 19).headD 0) ((Q 17).headD 0)
        (exitCarry (Q 17).tail.reverse 1) (B.headD 0)
        (exitCarry B.tail.reverse 1) := by
    simpa only [h17] using hp
  exact ⟨hends,htrace,h19,hjoined,hbound.2.2⟩

theorem returning_phase12_two_fifteen_nineteen_head_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B := by
  obtain ⟨hends,B,htrace⟩ := returning_phase12_two_eighteen_trace Q h P hrow12
  obtain ⟨_,_,_,_,_,hrow14⟩ := returning_phase12_two_fourteen_prefix Q h P hrow12
  exact ⟨B,returning_phase15_trace_head_coupling Q h (phase12Prefix P) B
    hrow14 hends htrace⟩

#print axioms returning_phase15_trace_head_coupling
#print axioms returning_phase12_two_fifteen_nineteen_head_trace
end UniformCapLeftTailDynamics
