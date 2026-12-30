import P196.W20ScalarT240.Terminal21TripleFutureActual

namespace W20ScalarT240.Terminal21RigidFuture
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem caps_phase21_to24_rigid
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+21) []).take 2=[9,5] ∧
    (rows.getD (base+22) []).take 2=[18,11] ∧
    (rows.getD (base+23) []).take 2=[16,11] ∧
    (rows.getD (base+24) []).take 2=[14,3] := by
  obtain ⟨c,ca,q21,q22,q23,q24⟩ :=
    Terminal21CarryOne.caps_phase21_one_pair_profile width rows hc base hb
  have c0 : c.val=0 := ca.trans
    (Terminal21TripleFuture.caps_phase23_cut2_zero width rows hc base hb)
  exact ⟨by simpa only [c0] using q21,by simpa only [c0] using q22,
    by simpa only [c0] using q23,by simpa only [c0] using q24⟩

theorem caps_phase25_forward_rigid
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 2=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 2=0 ∧
    (rows.getD (base+25) []).take 2=[8,12] ∧
    (rows.getD (base+26) []).take 2=[17,5] ∧
    (rows.getD (base+27) []).take 2=[14,13] ∧
    (rows.getD (base+28) []).take 2=[9,7] := by
  obtain ⟨a,aa,c0,q25,q26,q27,q28⟩ :=
    Terminal25PairFuture.caps_phase25_pair_profile width rows hc base hb
  have known := Terminal21TripleFuture.caps_phase25_pair_twelve width rows hc base hb
  have value := congrArg (fun q : List Nat => q.getD 1 0) (known.symm.trans q25)
  change 12=17-5*a.val at value
  have a1 : a.val=1 := by omega
  exact ⟨aa.symm.trans a1,c0,known,by simpa only [a1] using q26,q27,q28⟩

#print axioms caps_phase21_to24_rigid
#print axioms caps_phase25_forward_rigid
end W20ScalarT240.Terminal21RigidFuture
