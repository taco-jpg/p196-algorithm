import P196.W20ScalarT240.Terminal17ZeroFiveFutureAlgebra
import P196.W20ScalarT240.Terminal17ThreeFutureActual
import P196.W20ScalarT240.Terminal21PairFutureActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

/-! Four actual prefix edges attach the k=0/5 families to the already proved
global phase21 pair formula. Every suffix carry belongs to the SAME row
sequence; no new future-head or selection premise is introduced. -/
namespace W20ScalarT240.Terminal17ZeroFiveFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

def ActualZeroFiveProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ZeroFiveRowsProfile
    ((rows.getD (base+19) []).take 3)
    ((rows.getD (base+20) []).take 3)
    ((rows.getD (base+21) []).take 2)
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2)

theorem caps_phase17_zero_five_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (k r : Nat) (hk : k=0 ∨ k=5)
    (hentry : (rows.getD (base+17) []).take 3=[10,k,r]) :
    ActualZeroFiveProfile rows base := by
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have rb : r≤18 := ports.2.2.1 r (List.mem_of_mem_take (by rw [hentry]; simp))
  have prior := caps_phase17_triple_profile width rows hc base hb hw k r hentry
  let K : Fin 19 := ⟨k,by omega⟩
  let R : Fin 19 := ⟨r,Nat.lt_succ_of_le rb⟩
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 3 (by decide) hw 3 (by decide)
  have q18 : (rows.getD (base+18) []).take 3=row18 K R a := by
    change (rows.getD (base+18) []).take 3=
      (step 17 ((rows.getD (base+17) []).take 3) a.val).take 3 at e17
    simpa only [hentry,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 3 (by decide) hw 3 (by decide)
  have q19 : (rows.getD (base+19) []).take 3=row19 K R a b := by
    change (rows.getD (base+19) []).take 3=
      (step 18 ((rows.getD (base+18) []).take 3) b.val).take 3 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 3 (by decide) hw 3 (by decide)
  have q20 : (rows.getD (base+20) []).take 3=row20 K R a b c := by
    change (rows.getD (base+20) []).take 3=
      (step 19 ((rows.getD (base+19) []).take 3) c.val).take 3 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 3 (by decide) hw 2 (by decide)
  have q21 : (rows.getD (base+21) []).take 2=row21 K R a b c d := by
    change (rows.getD (base+21) []).take 2=
      (step 20 ((rows.getD (base+20) []).take 3) d.val).take 2 at e20
    simpa only [q20,row21] using e20
  have acut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=a.val :=
    aa.symm
  have ccut : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=c.val :=
    ca.symm
  have dcut : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 3=d.val :=
    da.symm
  rw [acut] at prior
  obtain ⟨u,v,ua,va,actual21,_actual22,_actual23,_actual24⟩ :=
    Terminal21PairFuture.caps_phase21_pair_profile width rows hc base hb
  have ucut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=u.val :=
    ua.symm
  have vcut : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=v.val :=
    va.symm
  have future : row21 K R a b c d=[9,1+4*u.val+2*v.val] := q21.symm.trans actual21
  have result := zero_five_future K R a b c d u v hk prior future
  simpa only [ActualZeroFiveProfile,q19,q20,q21,ccut,dcut,ucut,vcut] using result

theorem caps_phase17_zero_five_cut21_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (k r : Nat) (hk : k=0 ∨ k=5)
    (hentry : (rows.getD (base+17) []).take 3=[10,k,r]) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 := by
  exact (caps_phase17_zero_five_future width rows hc base hb hw k r hk hentry).1

#print axioms caps_phase17_zero_five_future
#print axioms caps_phase17_zero_five_cut21_one
end W20ScalarT240.Terminal17ZeroFiveFuture
