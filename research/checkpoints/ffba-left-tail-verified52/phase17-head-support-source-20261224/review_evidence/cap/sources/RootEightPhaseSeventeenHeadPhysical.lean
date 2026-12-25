import P196.UniformCapLeftTailDynamics.RootEightPhaseSeventeenHeadSupport
import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPhysical

/-! Apply the head support to the SAME phase15 tail B and the SAME
ReturningLeftCap trajectory. Both complete physical traces are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseSeventeenHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase15_trace_phase17_head_support
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (htrace : PhaseSixteenEighteenTrace Q B) :
    let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
    let E := phase16Prefix D
    let U := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
    PhaseSixteenEighteenTrace Q B ∧ PhaseEighteenTwentyTrace Q U ∧
      E.headD 0∈[3,4,7,8,9] ∧ (Q 17).headD 0∈[3,4,7,8,9] := by
  dsimp only
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let E := phase16Prefix D
  let U := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  have ht := htrace
  rcases ht with ⟨_,_,_,_,_,hD,_,h17,hE,h18,_,hrE,_,_,_⟩
  have htwenty := returning_phase18_twenty_prefix Q h U h18
  have hp := htwenty
  rcases hp with ⟨hU,_,hA,_,hmap,_,_,hrA,_⟩
  have hs := phase16_eighteen_head_support D E U (Q 19)
    hD hE hU hA rfl hrE rfl hmap hrA
  refine ⟨htrace,htwenty,hs,?_⟩
  simpa only [h17] using hs

theorem returning_phase12_two_phase17_head_support
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseEighteenTwentyTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        (phase16Prefix
          (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)).headD 0
            ∈[3,4,7,8,9] ∧
        (Q 17).headD 0∈[3,4,7,8,9] := by
  obtain ⟨hends,B,htrace⟩ := returning_phase12_two_eighteen_trace Q h P hrow12
  exact ⟨hends,B,returning_phase15_trace_phase17_head_support Q h B htrace⟩

#print axioms returning_phase15_trace_phase17_head_support
#print axioms returning_phase12_two_phase17_head_support
end UniformCapLeftTailDynamics
