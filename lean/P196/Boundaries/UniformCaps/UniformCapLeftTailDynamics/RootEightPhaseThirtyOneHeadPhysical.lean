import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveHeadPhysical

/-! Add the correlated phase31 head to the same complete returning trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase31_thirty_eight_first_head_states
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (hheads : PhaseThirtyThreeHeadState ((Q 33).headD 0)
      (exitCarry (Q 33).tail.reverse 1)
      ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1)) :
    Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0) (exitCarry (Q 31).tail.reverse 0)
        ((Q 33).headD 0) := by
  rcases htrace with ⟨h31,_,hr31,hrow32,h32,hm32,_⟩
  have hs : (Q 33).headD 0=9 ∨ (Q 33).headD 0=10 ∨ (Q 33).headD 0=12 := by
    rcases hheads with ⟨ha,_,_,_⟩|⟨ha,_,_,_⟩|⟨ha,_,_,_⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  exact phase32_nine_ten_twelve_head_pullback
    (Q 31) (Q 32) (Q 33) h31 h32 hr31 hrow32 hm32 hs

theorem returning_phase12_two_phase31_head_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
          ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) ∧
        PhaseThirtyOneThirtyEightTrace Q ∧
        PhaseThirtyThreeHeadState ((Q 33).headD 0) (exitCarry (Q 33).tail.reverse 1)
          ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
        ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
        Q 31≠[] ∧
        PhaseThirtyOneHeadState ((Q 31).headD 0) (exitCarry (Q 31).tail.reverse 0)
          ((Q 33).headD 0) := by
  obtain ⟨hends,B,h16,h19,h23,h27,h25,h31,h33,hq34⟩ :=
    returning_phase12_two_phase33_head_states Q h U hrow12
  exact ⟨hends,B,h16,h19,h23,h27,h25,h31,h33,hq34,
    phase31_thirty_eight_first_head_states Q h31 h33⟩

#print axioms phase31_thirty_eight_first_head_states
#print axioms returning_phase12_two_phase31_head_states
end UniformCapLeftTailDynamics
