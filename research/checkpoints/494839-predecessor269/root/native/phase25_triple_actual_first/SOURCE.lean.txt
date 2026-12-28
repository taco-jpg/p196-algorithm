import P196.W20ScalarT240.Terminal25TripleFutureAlgebra
import P196.W20ScalarT240.Terminal29PairFutureActual

namespace W20ScalarT240.Terminal25TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_three_from_pair (q : List Nat) (hq : 3≤q.length) :
    q.take 3=q.take 2 ++ [q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

theorem caps_phase25_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ r : Fin 19, ∃ a b c d u : Fin 2,
      r.val=(rows.getD (base+25) []).getD 2 0 ∧
      a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 3 ∧
      b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 3 ∧
      c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 3 ∧
      d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 3 ∧
      u.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2 ∧
      (rows.getD (base+25) []).take 3=[8,12,r.val] ∧
      RowsProfile ((rows.getD (base+26) []).take 3)
        ((rows.getD (base+27) []).take 3) ((rows.getD (base+28) []).take 3)
        ((rows.getD (base+29) []).take 2) r.val a.val c.val d.val u.val := by
  have hw : 3≤width := caps_width_three width rows hc
  have rigid := Terminal21RigidFuture.caps_phase25_forward_rigid width rows hc base hb
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (by omega))
  let r : Nat := (rows.getD (base+25) []).getD 2 0
  have q25 : (rows.getD (base+25) []).take 3=[8,12,r] := by
    rw [take_three_from_pair _ (by rw [ports25.1]; exact hw),rigid.2.2.1]
    rfl
  have rb : r≤18 := ports25.2.2.1 r
    (List.mem_of_mem_take (by rw [q25]; simp))
  let R : Fin 19 := ⟨r,by omega⟩
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) [])
      (scalarCarry (base+25)) 3 := aa
  have q26 : (rows.getD (base+26) []).take 3=row26 R a := by
    change (rows.getD (base+26) []).take 3=
      (step 25 ((rows.getD (base+25) []).take 3) a.val).take 3 at e25
    simpa only [q25,row26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 3 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) [])
      (scalarCarry (base+26)) 3 := ba
  have q27 : (rows.getD (base+27) []).take 3=row27 R a b := by
    change (rows.getD (base+27) []).take 3=
      (step 26 ((rows.getD (base+26) []).take 3) b.val).take 3 at e26
    simpa only [q26,row27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) [])
      (scalarCarry (base+27)) 3 := ca
  have q28 : (rows.getD (base+28) []).take 3=row28 R a b c := by
    change (rows.getD (base+28) []).take 3=
      (step 27 ((rows.getD (base+27) []).take 3) c.val).take 3 at e27
    simpa only [q27,row28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 3 (by decide) hw 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) [])
      (scalarCarry (base+28)) 3 := da
  have q29 : (rows.getD (base+29) []).take 2=row29 R a b c d := by
    change (rows.getD (base+29) []).take 2=
      (step 28 ((rows.getD (base+28) []).take 3) d.val).take 2 at e28
    simpa only [q28,row29] using e28
  have rec25 := highCarryAt_eq (rows.getD (base+25) [])
    (scalarCarry (base+25)) 2 (by rw [ports25.1]; omega)
  rw [←acut] at rec25
  have g25 : (R.val+a.val)/10=1 := rec25.symm.trans rigid.1
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (by omega))
  have cell27 : (rows.getD (base+27) []).getD 2 0=(row27 R a b).getD 2 0 := by
    have value := congrArg (fun q : List Nat => q.getD 2 0) q27
    dsimp only at value
    rw [take_getD _ 3 2 (by decide)] at value
    exact value
  have rec27 := highCarryAt_eq (rows.getD (base+27) [])
    (scalarCarry (base+27)) 2 (by rw [ports27.1]; omega)
  rw [cell27,←ccut] at rec27
  have g27 : ((row27 R a b).getD 2 0+c.val)/10=0 :=
    rec27.symm.trans rigid.2.1
  obtain ⟨u,ucut,_cut31,good29,_good30,_good31,_good32⟩ :=
    Terminal29PairFuture.caps_phase29_forward_profile width rows hc base hb
  have result := certificate R a b c d u g25 g27 (q29.symm.trans good29)
  refine ⟨R,a,b,c,d,u,rfl,acut,bcut,ccut,dcut,ucut,q25,?_⟩
  simpa only [q26,q27,q28,q29] using result

theorem caps_phase25_third_cut29_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Entry ((rows.getD (base+25) []).getD 2 0)
      (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 3)
      ((rows.getD (base+29) []).getD 1 0)
      (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2) := by
  obtain ⟨r,a,_b,c,d,u,rvalue,aa,_ba,_ca,_da,ua,_q25,profile⟩ :=
    caps_phase25_triple_profile width rows hc base hb
  have value := congrArg (fun q : List Nat => q.getD 1 0) profile.2.2.2
  dsimp only at value
  rw [take_getD _ 2 1 (by decide)] at value
  rw [value]
  simpa only [rvalue,aa,ua] using profile_entry r.val a.val c.val d.val u.val profile.1

theorem caps_phase25_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+25) []).getD 2 0=10 ∨
    (rows.getD (base+25) []).getD 2 0=11 ∨
    (rows.getD (base+25) []).getD 2 0=14 ∨
    (rows.getD (base+25) []).getD 2 0=15 ∨
    (rows.getD (base+25) []).getD 2 0=16 := by
  exact entry_third_cover _ _ _ _
    (caps_phase25_third_cut29_profile width rows hc base hb)

#print axioms caps_phase25_triple_profile
#print axioms caps_phase25_third_cut29_profile
#print axioms caps_phase25_third_cover
end W20ScalarT240.Terminal25TripleFuture
