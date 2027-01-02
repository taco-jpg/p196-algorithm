import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveHeads

/-! Join the correlated phase33/35 heads to the original complete Q trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase31_thirty_eight_head_states
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q) :
    PhaseThirtyThreeHeadState ((Q 33).headD 0) (exitCarry (Q 33).tail.reverse 1)
      ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
    ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) := by
  rcases htrace with ⟨_,_,_,_,h32,hm32,h33,hrow34,_,hr33,h34,hm34,
    h35,hrow36,_,hr35,h36,hm36,_,_,_,hne37,hhead37,_⟩
  have hbound : (Q 33).headD 0≤13 := by
    have hb := phase32_prefix_head_le_thirteen (Q 32) h32
    rw [hm32] at hb
    cases ha : Q 33 with
    | nil => simp [ha]
    | cons a S =>
      simpa only [ha,List.cons_append,List.headD_cons] using hb
  exact phase34_thirty_six_head_states
    (Q 33) (Q 34) (Q 35) (Q 36) (Q 37)
    h33 h34 h35 h36 hbound hr33 hr35 hrow34 hrow36 hm34 hm36 hne37 hhead37

theorem returning_phase12_two_phase33_head_states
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
        ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) := by
  obtain ⟨hends,B,h16,h19,h23,h27,h25,h31⟩ :=
    returning_phase12_two_thirty_eight_trace Q h U hrow12
  exact ⟨hends,B,h16,h19,h23,h27,h25,h31,phase31_thirty_eight_head_states Q h31⟩

#print axioms phase31_thirty_eight_head_states
#print axioms returning_phase12_two_phase33_head_states
end UniformCapLeftTailDynamics
