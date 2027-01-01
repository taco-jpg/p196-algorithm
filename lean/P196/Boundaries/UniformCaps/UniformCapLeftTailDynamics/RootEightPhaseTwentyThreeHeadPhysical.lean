import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion

/-! Join the independently constrained early and late heads on the SAME
physical Q, keeping the original phase15 witness B and every full trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- The original B is taken once from the earlier exclusion theorem.
Later facts are derived directly from its same Q; no independent B
witness or independently chosen carry bits are identified with it. -/
theorem returning_phase12_two_phase23_head_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      B.headD 0≠14 ∧ B.headD 0≠9 ∧
      (((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
       ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1)) ∧
      (Q 19).headD 0=13 ∧ (Q 21).headD 0=7 ∧
      exitCarry (Q 19).tail.reverse 0=0 ∧
      exitCarry (Q 21).tail.reverse 1=1 ∧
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
        ((Q 33).headD 0) ∧
      (Q 29).headD 0≠9 ∧
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      exitCarry (Q 25).tail.reverse 0=1 := by
  obtain ⟨B,htrace,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail⟩ :=
    returning_phase12_two_phase19_head_thirteen Q h P hrow12
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have h25 := phase25_twenty_nine_head_states Q h23 h27
  have h31 := returning_phase31_thirty_eight_trace Q h
  obtain ⟨h33,hq34⟩ := phase31_thirty_eight_head_states Q h31
  obtain ⟨h31ne,hs31⟩ := phase31_thirty_eight_first_head_states Q h31 h33
  have h29 := phase29_nine_head_excluded Q h27 hs31
  have h29remaining : (Q 29).headD 0=10 ∨ (Q 29).headD 0=14 := by
    have ht := h27
    rcases ht with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcases⟩
    rcases hcases with ⟨h9,_,_⟩|⟨h10,_⟩|⟨h14,_,_⟩
    · exact False.elim (h29 h9)
    · exact Or.inl h10
    · exact Or.inr h14
  have ht := htrace
  rcases ht with ⟨_,_,h19,_⟩
  rcases h19 with ⟨_,h20,_⟩
  have hnew := phase21_twenty_nine_correlated_head_states Q
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    h20 h23 h27 h21head h29
  have htail25 : exitCarry (Q 25).tail.reverse 0=1 := by
    have hs := hnew
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hs
    rcases hs with ⟨_,_,_,h1,_,_,_⟩|⟨_,_,_,h1,_,_,_⟩|
      ⟨_,_,_,h1,_,_,_⟩|⟨_,_,_,h1,_,_,_⟩ <;> exact h1
  exact ⟨B,htrace,hnot14,hnot9,hrows,h19head,h21head,h19tail,h21tail,
    h23,h27,h25,h31,h33,hq34,h31ne,hs31,h29,h29remaining,hnew,htail25⟩

#print axioms returning_phase12_two_phase23_head_states
end UniformCapLeftTailDynamics
