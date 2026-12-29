import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualTwentyThreeHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixPhysical

/-! Apply the accepted generic head-six consumer to the actual phase13
witness and SAME Q. The original complete global parent and the complete
generic consumer return are retained. No phase12 suffix premise is used.
The accepted second-cell support is reused without a scalar reproof.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
open PhaseThirteenActualTwentyThreeHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirteenActualTwentyThreeSixSources

theorem returning_phase23_six_actual_second_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h29head : (Q 29).headD 0=10)
    (h23head : (Q 23).headD 0=6) :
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
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentyOneSixSecondState (Q 21) (Q 22) := by
  have hParent := returning_actual_phase23_correlated_sources Q h
  have hCurrent := hParent.1
  obtain ⟨_,B,hTrace,_⟩ := hCurrent.1
  have h19 := hCurrent.2.1
  have h19head := hCurrent.2.2.1
  have h19tail := hCurrent.2.2.2.1
  have h21head := hCurrent.2.2.2.2
  have h20 := h19.2.1
  rcases h20 with ⟨_,_,_,_,_,_,_,_,_,_,h21states⟩
  have h21tail : exitCarry (Q 21).tail.reverse 1=1 := by
    rcases h21states with ⟨h3,_⟩|⟨_,ht⟩
    · exact False.elim ((by decide : (7 : Nat)≠3) (h21head.symm.trans h3))
    · exact ht
  have hData := hParent
  rcases hData with ⟨_,h23,_,_,_,_,_,_,_,hState,_,h25tail⟩
  have h23tail : exitCarry (Q 23).tail.reverse 1=0 := by
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hState
    rcases hState with ⟨_,ht,_,_,_,_,_⟩|⟨_,_,_,_,_,_,h14⟩|
      ⟨_,ht,_,_,_,_,_⟩|⟨_,_,_,_,_,_,h14⟩
    · exact ht
    · exact False.elim ((by decide : (10 : Nat)≠14) (h29head.symm.trans h14))
    · exact ht
    · exact False.elim ((by decide : (10 : Nat)≠14) (h29head.symm.trans h14))
  have hNew := phase23_six_from_earlier_trace Q (Q 13) B hTrace
    h19head h19tail h21head h21tail h23 h23head h23tail h25tail
  exact ⟨hParent,B,hNew⟩

#print axioms returning_phase23_six_actual_second_sources
end PhaseThirteenActualTwentyThreeSixSources
end UniformCapLeftTailDynamics
