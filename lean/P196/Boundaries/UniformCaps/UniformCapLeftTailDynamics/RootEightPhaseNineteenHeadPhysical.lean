import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseNineteenHead
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyPhysical

/-! The SAME physical return fixes the phase19 head and its actual
reverse-tail carry, retaining both complete later traces. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseNineteenHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseNineteenHeadTrace (Q : Nat → List Nat) (U : List Nat) : Prop :=
  PhaseEighteenTwentyTrace Q U ∧
    PhaseTwentyTwentyThreeTrace Q
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) ∧
    (((Q 19).headD 0=11 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
       (Q 21).headD 0=3) ∨
     ((Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
       (Q 21).headD 0=7))

theorem returning_phase18_twenty_three_head
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow18 : Q 18=U) :
    PhaseNineteenHeadTrace Q U := by
  have h18trace := returning_phase18_twenty_prefix Q h U hrow18
  have hrow20 := h18trace.2.2.2.2.2.1
  have h20trace := returning_phase20_twenty_three_prefix Q h
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) hrow20
  refine ⟨h18trace,h20trace,?_⟩
  rcases h18trace with ⟨hU,_,hA,hAne,hmap18,_,_,hr,_⟩
  rcases h20trace with ⟨hW,_,_,hmap20,_,_,_,_,_,_,hheads⟩
  have hbound := phase18_prefix_head_le_thirteen U hU
  have hhead : (PhaseEighteenPrefix.phase18Prefix U).headD 0=
      (Q 19).headD 0 := by
    rw [hmap18]
    cases ht : Q 19 with
    | nil => exact False.elim (hAne ht)
    | cons a B => rfl
  rw [hhead] at hbound
  have hs : (Q 21).headD 0=3 ∨ (Q 21).headD 0=7 := by
    rcases hheads with ⟨h3,_⟩|⟨h7,_⟩
    · exact Or.inl h3
    · exact Or.inr h7
  exact phase20_head_predecessor (Q 19) (Q 21) hA hW hbound hr hmap20 hs

theorem returning_phase12_two_twenty_three_head_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) := by
  obtain ⟨hends,B,h16,h18⟩ := returning_phase12_two_twenty_trace Q h U hrow12
  refine ⟨hends,B,h16,?_⟩
  rcases h18 with ⟨_,hrow18,_,_,_,_,_,_,_⟩
  exact returning_phase18_twenty_three_head Q h _ hrow18

#print axioms returning_phase18_twenty_three_head
#print axioms returning_phase12_two_twenty_three_head_trace
end UniformCapLeftTailDynamics
