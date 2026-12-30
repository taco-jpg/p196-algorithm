import P196.W20ScalarT240.Terminal17LowFourthAlgebra
import P196.W20ScalarT240.Terminal17BackwardActual
import P196.W20ScalarT240.Terminal21RigidFutureActual
import P196.W20ScalarT240.Terminal13LowFourthActual

namespace W20ScalarT240.Terminal17LowFourth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_four_from_triple (q : List Nat) (hq : 4≤q.length) :
    q.take 4=q.take 3 ++ [q.getD 3 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs =>
        cases zs with
        | nil => simp at hq
        | cons w ws => rfl

theorem caps_phase17_low_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,6+2*k.val])
    (hcarry : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=k.val) :
    ∃ w : Fin 19, ∃ a b c d e : Fin 2,
      w.val=(rows.getD (base+17) []).getD 3 0 ∧
      a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4 ∧
      b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 4 ∧
      c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4 ∧
      d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 4 ∧
      e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3 ∧
      (rows.getD (base+17) []).take 4=[10,7,6+2*k.val,w.val] ∧
      Profile k.val w.val a.val b.val c.val d.val e.val
        ((rows.getD (base+18) []).take 4) ((rows.getD (base+19) []).take 4)
        ((rows.getD (base+20) []).take 4) ((rows.getD (base+21) []).take 3) := by
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (by omega))
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (by omega))
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  let w := (rows.getD (base+17) []).getD 3 0
  have q17 : (rows.getD (base+17) []).take 4=[10,7,6+2*k.val,w] := by
    rw [take_four_from_triple _ (by rw [ports17.1]; exact hw),hentry]
    rfl
  have wb : w≤18 := ports17.2.2.1 w (List.mem_of_mem_take (by rw [q17]; simp))
  let W : Fin 19 := ⟨w,by omega⟩
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4 := aa
  have q18 : (rows.getD (base+18) []).take 4=row18 k W a := by
    change (rows.getD (base+18) []).take 4=
      (step 17 ((rows.getD (base+17) []).take 4) a.val).take 4 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 4 := ba
  have q19 : (rows.getD (base+19) []).take 4=row19 k W a b := by
    change (rows.getD (base+19) []).take 4=
      (step 18 ((rows.getD (base+18) []).take 4) b.val).take 4 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4 := ca
  have q20 : (rows.getD (base+20) []).take 4=row20 k W a b c := by
    change (rows.getD (base+20) []).take 4=
      (step 19 ((rows.getD (base+19) []).take 4) c.val).take 4 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 4 := da
  have q21 : (rows.getD (base+21) []).take 3=row21 k W a b c d := by
    change (rows.getD (base+21) []).take 3=
      (step 20 ((rows.getD (base+20) []).take 4) d.val).take 3 at e20
    simpa only [q20,row21] using e20
  let e0 := highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3
  have eb : e0≤1 := ports21.2.2.2.2.1 3
  let E : Fin 2 := ⟨e0,by omega⟩
  have ecut : E.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3 := rfl
  have rec17 := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 3 (by rw [ports17.1]; omega)
  rw [←acut] at rec17
  have gate17 : (W.val+a.val)/10=k.val := rec17.symm.trans hcarry
  have common := Terminal17Backward.caps_phase19_common_future width rows hc base hb
  have triple19 : (row19 k W a b).take 3=[6,7,9] ∨
      (row19 k W a b).take 3=[6,7,14] := by
    rw [←q19]
    simpa only [List.take_take] using common.2.2.1
  have triple20 : (row20 k W a b c).take 3=[12,15,9] := by
    rw [←q20]
    simpa only [List.take_take] using common.2.2.2
  have rec19 := highCarryAt_eq (rows.getD (base+19) [])
    (scalarCarry (base+19)) 3 (by rw [ports19.1]; omega)
  rw [←ccut] at rec19
  have gate19 : ((row19 k W a b).getD 3 0+c.val)/10=1 := by
    rw [←q19,take_getD _ 4 3 (by decide)]
    exact rec19.symm.trans common.1
  have rec20 := highCarryAt_eq (rows.getD (base+20) [])
    (scalarCarry (base+20)) 3 (by rw [ports20.1]; omega)
  rw [←dcut] at rec20
  have gate20 : ((row20 k W a b c).getD 3 0+d.val)/10=0 := by
    rw [←q20,take_getD _ 4 3 (by decide)]
    exact rec20.symm.trans common.2.1
  have pair21 : (row21 k W a b c d).take 2=[9,5] := by
    rw [←q21]
    simpa only [List.take_take] using
      (Terminal21RigidFuture.caps_phase21_to24_rigid width rows hc base hb).1
  have entry21 : Terminal21TripleFuture.Entry ((row21 k W a b c d).getD 2 0) E.val := by
    rw [←q21,take_getD _ 3 2 (by decide)]
    exact (Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb).2.1
  have result := certificate k W a b c d E gate17 triple19 gate19 triple20 gate20 pair21 entry21
  refine ⟨W,a,b,c,d,E,rfl,acut,bcut,ccut,dcut,ecut,q17,?_⟩
  simpa only [q18,q19,q20,q21] using result

theorem caps_phase17_low_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,6+2*k.val])
    (hcarry : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=k.val) :
    FourthCover k.val ((rows.getD (base+17) []).getD 3 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4) := by
  obtain ⟨w,a,b,c,d,e,ww,aa,_ba,_ca,_da,_ea,_q17,p⟩ :=
    caps_phase17_low_fourth_profile width rows hc base hb hw k hentry hcarry
  simpa only [ww,aa] using profile_cover k.val w.val a.val b.val c.val d.val e.val _ _ _ _ p

theorem caps_phase11_low_seventeen_fourth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    ∃ k : Fin 2, ∃ w : Nat,
      (rows.getD (base+17) []).take 4=[10,7,6+2*k.val,w] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=k.val ∧
      Profile k.val w
        (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4)
        (highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 4)
        (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4)
        (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 4)
        (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)
        ((rows.getD (base+18) []).take 4) ((rows.getD (base+19) []).take 4)
        ((rows.getD (base+20) []).take 4) ((rows.getD (base+21) []).take 3) := by
  have future := Terminal13LowFourth.caps_phase15_low11_future width rows hc base hb hw k11 hentry
  have earlier : ∃ k : Fin 2,
      (rows.getD (base+17) []).take 3=[10,7,6+2*k.val] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=k.val := by
    rcases future.2 with low | high
    · exact ⟨0,low.2.2.1,low.2.2.2⟩
    · exact ⟨1,high.2.2.1,high.2.2.2⟩
  obtain ⟨k,q17triple,h17⟩ := earlier
  obtain ⟨w,a,b,c,d,e,_ww,aa,ba,ca,da,ea,q17,p⟩ :=
    caps_phase17_low_fourth_profile width rows hc base hb hw k q17triple h17
  refine ⟨k,w.val,q17,h17,?_⟩
  simpa only [aa,ba,ca,da,ea] using p

#print axioms caps_phase17_low_fourth_profile
#print axioms caps_phase17_low_fourth_cover
#print axioms caps_phase11_low_seventeen_fourth
end W20ScalarT240.Terminal17LowFourth

