import P196.UniformCapLeftTailDynamics.RootEightPhaseTenEighteenThird
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEightTailZero

/-! The same earlier remainder guards and later phase15 witness. -/
namespace UniformCapLeftTailDynamics.PhaseTenSixFourteenJoint
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseFourteenPrefix
open PhaseTenEighteenThird PhaseElevenEightTailZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem returning_phase10_six_fourteen_joint_tail_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    ∃ D E B : List Nat, bounded D ∧ bounded E ∧ E≠[] ∧
      (R=5::18::9::D ∨ R=14::18::9::D) ∧
      exitCarry D.reverse ((z+1)/10)=0 ∧
      phase10Prefix R z=11::14::8::E ∧
      Q 11=(11::14::8::E)++[10] ∧
      Q 12=aligned (11::14::8::E) 1 1++[2] ∧
      exitCarry (8::E).reverse 1=0 ∧
      exitCarry (aligned (8::E) 1 1).reverse 0=1 ∧
      exitCarry E.reverse 1=0 ∧
      (Q 13).tail.tail.headD 0=7 ∧ Q 15=11::B ∧
      phase14Prefix (Q 14)=(11::B)++[16] ∧
      B.headD 0=12 ∧ (B.tail.headD 0=14 ∨ B.tail.headD 0=15) ∧
      PhaseFifteenTwelveOneSecondTrace Q B := by
  obtain ⟨T,D,hT,hD,hword,h11,h12,hTr,hUr,h8,hDr,hR⟩ :=
    returning_phase10_six_fourteen_three_cell_predecessors
      Q h R z hz hrow10 hhead13 hsecond13
  cases T with
  | nil => simp at h8
  | cons t E =>
    have ht : t=8 := by simpa only [List.headD_cons] using h8
    subst t
    have hE : bounded E := by
      intro x hx
      exact hT x (List.mem_cons_of_mem 8 hx)
    obtain ⟨B,hEr,hthird,h15,hmap,hB12,hBsecond,hBtrace⟩ :=
      returning_phase12_eight_tail_zero_second_states
        Q h E hE h12 hTr hUr hhead13 hsecond13
    have hEne : E≠[] := by
      intro he
      have hx := hEr
      rw [he] at hx
      simp [exitCarry] at hx
    exact ⟨D,E,B,hD,hE,hEne,hR,hDr,hword,h11,h12,
      hTr,hUr,hEr,hthird,h15,hmap,hB12,hBsecond,hBtrace⟩

#print axioms returning_phase10_six_fourteen_joint_tail_states
end UniformCapLeftTailDynamics.PhaseTenSixFourteenJoint
