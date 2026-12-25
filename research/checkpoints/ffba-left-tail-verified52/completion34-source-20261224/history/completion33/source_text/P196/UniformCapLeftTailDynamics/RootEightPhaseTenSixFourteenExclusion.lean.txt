import P196.UniformCapLeftTailDynamics.RootEightPhaseTenNineShift
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenJoint

/-! Exclude the remaining phase13 head6/second14 branch through the
complete finite phase10 remainder, with its original terminal inlet. -/
namespace UniformCapLeftTailDynamics.PhaseTenSixFourteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTenNineShift PhaseTenSixFourteenJoint
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase10_three_cell_nine_shift
    (r z : Nat) (D : List Nat) (hr : r=5 ∨ r=14)
    (hDr : exitCarry D.reverse ((z+1)/10)=0) :
    phase10Prefix (r::18::9::D) z=11::14::8::nineShift D z := by
  have h9 : exitCarry (9::D).reverse ((z+1)/10)=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hDr,
      Nat.reduceAdd,Nat.reduceDiv]
  have h18 : exitCarry (18::9::D).reverse ((z+1)/10)=1 := by
    calc
      exitCarry (18::9::D).reverse ((z+1)/10)=
          (18+exitCarry (9::D).reverse ((z+1)/10))/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=1 := by rw [h9]
  have htop : exitCarry (r::18::9::D).reverse ((z+1)/10)=(r+1)/10 := by
    calc
      exitCarry (r::18::9::D).reverse ((z+1)/10)=
          (r+exitCarry (18::9::D).reverse ((z+1)/10))/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=(r+1)/10 := by rw [h18]
  have hhi : (digits (r::18::9::D).reverse ((z+1)/10)).reverse=
      (r+1)%10::8::9::(digits D.reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,exit_append,exitCarry,
      List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,
      hDr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  rcases hr with rfl|rfl <;>
    simp only [phase10Prefix,hhi,htop,digits,exitCarry,nineShift,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons]

theorem returning_phase10_six_fourteen_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) : False := by
  obtain ⟨D,E,B,hD,_,_,hR,hDr,hword,_,_,_,_,hEr,_⟩ :=
    returning_phase10_six_fourteen_joint_tail_states
      Q h R z hz hrow10 hhead13 hsecond13
  have hfactor : phase10Prefix R z=11::14::8::nineShift D z := by
    rcases hR with h5|h14
    · rw [h5]
      exact phase10_three_cell_nine_shift 5 z D (Or.inl rfl) hDr
    · rw [h14]
      exact phase10_three_cell_nine_shift 14 z D (Or.inr rfl) hDr
  have hE : E=nineShift D z := by
    have he := hword.symm.trans hfactor
    exact (List.cons.inj ((List.cons.inj ((List.cons.inj he).2)).2)).2
  have hzero : exitCarry (nineShift D z).reverse 1=0 := by
    simpa only [hE] using hEr
  exact nineShift_no_reverse_zero D z hz hD hDr hzero

#print axioms phase10_three_cell_nine_shift
#print axioms returning_phase10_six_fourteen_rejected
end UniformCapLeftTailDynamics.PhaseTenSixFourteenExclusion
