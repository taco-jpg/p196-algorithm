import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualNineteenThirteen
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeadPhysical

/-! The actual phase13 producer now fixes the phase21 head without a
phase12 suffix premise. Reuse the accepted later same-Q producers and
the existing four-row classifier. The complete current early/late parent
and all three newly consumed physical traces are retained.
SOURCE_ONLY_UNCOMPILED; complete direct API qualification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirteenActualTwentyThreeHeads

theorem returning_actual_phase23_correlated_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (   ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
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
      exitCarry (Q 25).tail.reverse 0=1 := by
  have hcurrent :=
    PhaseThirteenActualNineteenThirteen.returning_phase19_thirteen_phase21_seven Q h
  have h21 : (Q 21).headD 0=7 := hcurrent.2.2.2.2
  have h20 := hcurrent.2.1.2.1
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have h31 := returning_phase31_thirty_eight_trace Q h
  obtain ⟨h33,hq34⟩ := phase31_thirty_eight_head_states Q h31
  obtain ⟨h31ne,hs31⟩ := phase31_thirty_eight_first_head_states Q h31 h33
  have h29 := phase29_nine_head_excluded Q h27 hs31
  have hnew := phase21_twenty_nine_correlated_head_states Q
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    h20 h23 h27 h21 h29
  have hlast :
      ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) ∧
        exitCarry (Q 25).tail.reverse 0=1 := by
    have hs := hnew
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hs
    rcases hs with ⟨_,_,_,hd,_,_,hz⟩|⟨_,_,_,hd,_,_,hz⟩|
      ⟨_,_,_,hd,_,_,hz⟩|⟨_,_,_,hd,_,_,hz⟩
    · exact ⟨Or.inl hz,hd⟩
    · exact ⟨Or.inr hz,hd⟩
    · exact ⟨Or.inl hz,hd⟩
    · exact ⟨Or.inr hz,hd⟩
  exact ⟨hcurrent,h23,h27,h31,h33,hq34,h31ne,hs31,h29,hnew,hlast⟩

#print axioms returning_actual_phase23_correlated_sources
end PhaseThirteenActualTwentyThreeHeads
end UniformCapLeftTailDynamics
