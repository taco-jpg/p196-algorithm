import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion

/-! The actual phase13 edge supplies the zero ports directly.
Every later trace uses Q13 itself. No phase12 suffix premise is added. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFifteenNineteenHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase13_actual_zero_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
      exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0 := by
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  exact phase13_four_prefix (Q 13) (Q 14) h13

theorem returning_phase13_actual_fourteen_ends
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseFourteenEnds Q (Q 13) := by
  obtain ⟨h14,hc,hr⟩ := returning_phase13_actual_zero_ports Q h
  exact returning_phase13_zero_phase15_ends Q h (Q 13) rfl hc hr h14

/-- The same actual Q13 and the same existential B supply both entire
physical traces and the accepted phase15/17/19 head relation. -/
theorem returning_phase13_actual_fifteen_nineteen_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B := by
  have hports := returning_phase13_actual_zero_ports Q h
  have hends := returning_phase13_actual_fourteen_ends Q h
  obtain ⟨B,h16⟩ := returning_phase15_ends_eighteen_trace Q h (Q 13) hends
  exact ⟨B,returning_phase15_trace_head_coupling Q h (Q 13) B
    hports.1 hends h16⟩

/-- The low-history head13 branch has two earlier physical origins.
The head14 row is rejected by its existing same-word theorem. -/
theorem returning_phase13_head13_early_split
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h19 : (Q 19).headD 0=13) :
    ∃ B, PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
      Q 15=11::B ∧
      (((Q 17).headD 0=4 ∧ B.headD 0=10 ∧ exitCarry B.tail.reverse 1=0) ∨
       ((Q 17).headD 0=9 ∧ B.headD 0=12 ∧ exitCarry B.tail.reverse 1=1)) := by
  obtain ⟨B,htrace⟩ := returning_phase13_actual_fifteen_nineteen_trace Q h
  have h14 := (returning_phase13_actual_zero_ports Q h).1
  have hnot14 : B.headD 0≠14 := by
    intro hB14
    exact returning_phase15_head_fourteen_rejected Q h (Q 13) B
      rfl h14 htrace hB14
  have hstate := htrace.2.2.2.1
  obtain ⟨_,_,h15,_⟩ := htrace.2.1
  refine ⟨B,htrace,h15,?_⟩
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hstate
  rcases hstate with ⟨ha,_,_,_,_⟩|⟨ha,_,_,_,_⟩|
    ⟨_,he,_,hx,hb⟩|⟨_,_,_,hx,_⟩|⟨_,he,_,hx,hb⟩
  · omega
  · omega
  · exact Or.inl ⟨he,hx,hb⟩
  · exact False.elim (hnot14 hx)
  · exact Or.inr ⟨he,hx,hb⟩

#print axioms returning_phase13_actual_zero_ports
#print axioms returning_phase13_actual_fourteen_ends
#print axioms returning_phase13_actual_fifteen_nineteen_trace
#print axioms returning_phase13_head13_early_split

end UniformCapLeftTailDynamics
