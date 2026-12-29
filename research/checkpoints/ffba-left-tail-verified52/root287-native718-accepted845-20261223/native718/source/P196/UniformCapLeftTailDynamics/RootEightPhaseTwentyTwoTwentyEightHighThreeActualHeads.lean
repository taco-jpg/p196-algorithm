import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualTwentyThreeHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyEightHighThreePhysical

/-! Join the actual early head supplier to the saved SAME-Q phase22--28
prefix rows. Both complete parents remain literal conjuncts. The two
head rows are projections of the existing accepted classifier, with the
actual phase29 head10 selecting its two applicable rows.
No finite inverse search or new scalar classification is used.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
open PhaseThirteenActualTwentyThreeHeads
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwoTwentyEightHighThreePhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoTwentyEightHighThreeActualHeads

abbrev ActualPhase29TenHeads (Q : Nat → List Nat) : Prop :=
  (((Q 23).headD 0=6 ∧ exitCarry (Q 23).tail.reverse 1=0 ∧
    (Q 25).headD 0=5 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
    (Q 27).headD 0=1 ∧ exitCarry (Q 27).tail.reverse 1=0) ∨
   ((Q 23).headD 0=7 ∧ exitCarry (Q 23).tail.reverse 1=0 ∧
    (Q 25).headD 0=7 ∧ exitCarry (Q 25).tail.reverse 0=1 ∧
    (Q 27).headD 0=5 ∧ exitCarry (Q 27).tail.reverse 1=1))

theorem returning_phase29_ten_actual_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 29).headD 0=10) :
    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13) ∧
      PhaseNineteenHeadTrace Q (Q 18) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeHeadState ((Q 33).headD 0)
        (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
      ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
      Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      (Q 29).headD 0≠9 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
      exitCarry (Q 25).tail.reverse 0=1) ∧
      (Q 29).headD 0=10 ∧ ActualPhase29TenHeads Q := by
  have hParent := returning_actual_phase23_correlated_sources Q h
  have hData := hParent
  rcases hData with ⟨_,_,_,_,_,_,_,_,_,hState,_,_⟩
  refine ⟨hParent,h10,?_⟩
  simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hState
  rcases hState with ⟨ha,hr,hb,hs,hc,ht,_⟩|
    ⟨_,_,_,_,_,_,hz⟩|⟨ha,hr,hb,hs,hc,ht,_⟩|⟨_,_,_,_,_,_,hz⟩
  · exact Or.inl ⟨ha,hr,hb,hs,hc,ht⟩
  · exact False.elim ((by decide : (10 : Nat)≠14) (h10.symm.trans hz))
  · exact Or.inr ⟨ha,hr,hb,hs,hc,ht⟩
  · exact False.elim ((by decide : (10 : Nat)≠14) (h10.symm.trans hz))

theorem returning_high_three_joint_actual_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R) :
    ((   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13) ∧
      PhaseNineteenHeadTrace Q (Q 18) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeHeadState ((Q 33).headD 0)
        (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
      ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
      Q 31≠[] ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      (Q 29).headD 0≠9 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
      exitCarry (Q 25).tail.reverse 0=1) ∧
      Phase29HighThreePhase22Rows Q R ∧ ActualPhase29TenHeads Q := by
  have hEarlier := returning_phase29_high_three_phase22_rows Q h R h29
  have h10 : (Q 29).headD 0=10 := by
    simpa only [highThreeTargetPrefix,List.cons_append,List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) h29
  have hHeads := returning_phase29_ten_actual_heads Q h h10
  exact ⟨hHeads.1,hEarlier,hHeads.2.2⟩

#print axioms returning_phase29_ten_actual_heads
#print axioms returning_high_three_joint_actual_sources
end PhaseTwentyTwoTwentyEightHighThreeActualHeads
end UniformCapLeftTailDynamics
