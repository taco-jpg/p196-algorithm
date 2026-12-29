import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualEarlyTrace
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical

/-! The accepted actual phase13 producer supplies the same V=Q13 and
its true phase14 aligned zero-port word. The two accepted generic
phase15 exclusions remove precisely the two head11 rows of the full
phase15/17/19 trace. No phase12 suffix premise is used.
The complete actual early and late parents remain in the returned trace.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
open PhaseFifteenNineteenHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirteenActualNineteenThirteen

theorem phase15_trace_head_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B) :
    PhaseFifteenNineteenHeadTrace Q V B ∧ (Q 19).headD 0=13 := by
  refine ⟨htrace,?_⟩
  have hstate := htrace.2.2.2.1
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hstate
  rcases hstate with ⟨_,_,_,hB9,_⟩|⟨_,_,_,hB12,hBtail⟩|
    ⟨ha,_,_,_,_⟩|⟨ha,_,_,_,_⟩|⟨ha,_,_,_,_⟩
  · exact False.elim
      (returning_phase15_head_nine_rejected Q h V B hrow14 htrace hB9)
  · exact False.elim
      (returning_phase15_head_twelve_zero_rejected Q h V B htrace hB12 hBtail)
  · exact ha
  · exact ha
  · exact ha

theorem returning_phase13_nineteen_thirteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13 := by
  have hports := returning_phase13_actual_zero_ports Q h
  obtain ⟨B,htrace⟩ := returning_phase13_actual_fifteen_nineteen_trace Q h
  have hcurrent := phase15_trace_head_thirteen Q h (Q 13) B hports.1 htrace
  exact ⟨hports,B,hcurrent⟩

theorem returning_phase19_thirteen_phase21_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ((Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0) ∧
      ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
        (Q 19).headD 0=13) ∧
      PhaseNineteenHeadTrace Q (Q 18) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7 := by
  have hearly := returning_phase13_nineteen_thirteen_sources Q h
  obtain ⟨B,htrace,h19⟩ := hearly.2
  have hlate := returning_phase18_twenty_three_head Q h (Q 18) rfl
  have hrow : exitCarry (Q 19).tail.reverse 0=0 ∧ (Q 21).headD 0=7 := by
    rcases hlate.2.2 with ⟨h11,_,_⟩|⟨_,hr,h7⟩
    · exact False.elim
        ((by decide : (13 : Nat)≠11) (h19.symm.trans h11))
    · exact ⟨hr,h7⟩
  exact ⟨hearly,hlate,h19,hrow⟩

theorem returning_phase21_head_three_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h21 : (Q 21).headD 0=3) : False := by
  have hcurrent := returning_phase19_thirteen_phase21_seven Q h
  have h7 : (Q 21).headD 0=7 := hcurrent.2.2.2.2
  exact (by decide : (3 : Nat)≠7) (h21.symm.trans h7)

#print axioms phase15_trace_head_thirteen
#print axioms returning_phase13_nineteen_thirteen_sources
#print axioms returning_phase19_thirteen_phase21_seven
#print axioms returning_phase21_head_three_impossible
end PhaseThirteenActualNineteenThirteen
end UniformCapLeftTailDynamics
