import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyOneThreeSixExclusion

/-! The whole actual phase21 head-three arm retains only the two
phase23 head-seven rows from the existing correlated head-state theorem.
All original phase19, phase23 and phase27 traces remain first conjuncts.
This is a conditional refinement, not a whole head-three exclusion.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
open PhaseTwentyOneCompleteHeadStates PhaseTwentyOneThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyOneThreeHeadSources

abbrev PhaseTwentyOneThreeLateRows (Q : Nat → List Nat) : Prop :=
  (((Q 23).headD 0=7 ∧ exitCarry (Q 23).tail.reverse 1=0 ∧
      (Q 25).headD 0=7 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
      (Q 27).headD 0=5 ∧ exitCarry (Q 27).tail.reverse 1=1 ∧
      (Q 29).headD 0=10) ∨
   ((Q 23).headD 0=7 ∧ exitCarry (Q 23).tail.reverse 1=1 ∧
      (Q 25).headD 0=8 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
      (Q 27).headD 0=7 ∧ exitCarry (Q 27).tail.reverse 1=1 ∧
      (Q 29).headD 0=14))

theorem phase19_head_three_correlated_sources
    (Q : Nat → List Nat) (U : List Nat)
    (h19 : PhaseNineteenHeadTrace Q U)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h21 : (Q 21).headD 0=3) (h29 : (Q 29).headD 0≠9) :
    PhaseNineteenHeadTrace Q U ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      (Q 19).headD 0=11 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=3 ∧ (Q 23).headD 0=7 ∧
      ((Q 27).headD 0=5 ∨ (Q 27).headD 0=7) ∧
      PhaseTwentyOneThreeLateRows Q := by
  have hlow : (Q 19).headD 0=11 ∧
      exitCarry (Q 19).tail.reverse 0=0 := by
    rcases h19.2.2 with ⟨ha,hc,_⟩|⟨_,_,h7⟩
    · exact ⟨ha,hc⟩
    · exact False.elim ((by decide : (3 : Nat)≠7) (h21.symm.trans h7))
  have hcomplete := phase21_twenty_nine_complete_correlated_head_states
    Q (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    h19.2.1 h23 h27 h29
  have rows := hcomplete.2.2.2
  simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at rows
  have hlate : (Q 23).headD 0=7 ∧
      ((Q 27).headD 0=5 ∨ (Q 27).headD 0=7) ∧
      PhaseTwentyOneThreeLateRows Q := by
    rcases rows with ⟨hp6,_,_,_,_,_,_⟩|⟨hp6,_,_,_,_,_,_⟩|
      ⟨hp,hc,hb,hd,ha,hk,hz⟩|⟨hp,hc,hb,hd,ha,hk,hz⟩
    · exact False.elim (phase19_three_six_impossible Q U h19 h21 hp6)
    · exact False.elim (phase19_three_six_impossible Q U h19 h21 hp6)
    · exact ⟨hp,Or.inl ha,Or.inl ⟨hp,hc,hb,hd,ha,hk,hz⟩⟩
    · exact ⟨hp,Or.inr ha,Or.inr ⟨hp,hc,hb,hd,ha,hk,hz⟩⟩
  exact ⟨h19,h23,h27,hlow.1,hlow.2,h21,hlate⟩

theorem returning_head_three_correlated_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h21 : (Q 21).headD 0=3) (h29 : (Q 29).headD 0≠9) :
    PhaseNineteenHeadTrace Q (Q 18) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      (Q 19).headD 0=11 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=3 ∧ (Q 23).headD 0=7 ∧
      ((Q 27).headD 0=5 ∨ (Q 27).headD 0=7) ∧
      PhaseTwentyOneThreeLateRows Q := by
  exact phase19_head_three_correlated_sources Q (Q 18)
    (returning_phase18_twenty_three_head Q h (Q 18) rfl)
    (returning_phase23_twenty_seven_prefix Q h (Q 23) rfl)
    (returning_phase27_thirty_one_prefix Q h (Q 27) rfl)
    h21 h29

#print axioms phase19_head_three_correlated_sources
#print axioms returning_head_three_correlated_sources
end PhaseTwentyOneThreeHeadSources
end UniformCapLeftTailDynamics
