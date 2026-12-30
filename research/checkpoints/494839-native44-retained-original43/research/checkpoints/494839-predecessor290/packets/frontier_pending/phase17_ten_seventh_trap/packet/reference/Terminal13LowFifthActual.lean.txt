import P196.W20ScalarT240.Terminal13LowFifthAlgebra
import P196.W20ScalarT240.Terminal11ZeroFiveFifthClosed
import P196.W20ScalarT240.Terminal17LowFourthActual

namespace W20ScalarT240.Terminal13LowFifth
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

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).length=width :=
  (edge_ports width t _ _ (actual_edge width rows hc t ht)).1

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_five_from_four (q : List Nat) (hq : 5≤q.length) :
    q.take 5=q.take 4 ++ [q.getD 4 0] := by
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
        | cons w ws =>
          cases ws with
          | nil => simp at hq
          | cons v vs => rfl

theorem caps_phase13_low_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    ∃ k : Fin 2, ∃ v : Fin 19, ∃ a b c d e : Fin 2,
      k.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 ∧
      v.val=(rows.getD (base+13) []).getD 4 0 ∧
      a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5 ∧
      b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5 ∧
      c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5 ∧
      d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5 ∧
      e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4 ∧
      (rows.getD (base+13) []).take 5=[8,6,6,8,v.val] ∧
      Profile k.val v.val a.val b.val c.val d.val e.val
        ((rows.getD (base+14) []).take 5) ((rows.getD (base+15) []).take 5)
        ((rows.getD (base+16) []).take 5) ((rows.getD (base+17) []).take 4) := by
  obtain ⟨k,ka,q13four,_h13,_h14,h15,_q14four,_q15four,_q16four,q17triple,h17⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase13_low11_eight_future width rows hc base hb hw k11 hentry
  have len13 := row_length width rows hc (base+13) (by omega)
  have len15 := row_length width rows hc (base+15) (by omega)
  let v := (rows.getD (base+13) []).getD 4 0
  have q13 : (rows.getD (base+13) []).take 5=[8,6,6,8,v] := by
    rw [take_five_from_four _ (by rw [len13]; exact hw),q13four]
    rfl
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have vb : v≤18 := ports13.2.2.1 v (List.mem_of_mem_take (by rw [q13]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5 := aa
  have q14 : (rows.getD (base+14) []).take 5=row14 V a := by
    change (rows.getD (base+14) []).take 5=
      (step 13 ((rows.getD (base+13) []).take 5) a.val).take 5 at e13
    simpa only [q13,row14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5 := ba
  have q15 : (rows.getD (base+15) []).take 5=row15 V a b := by
    change (rows.getD (base+15) []).take 5=
      (step 14 ((rows.getD (base+14) []).take 5) b.val).take 5 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5 := ca
  have q16 : (rows.getD (base+16) []).take 5=row16 V a b c := by
    change (rows.getD (base+16) []).take 5=
      (step 15 ((rows.getD (base+15) []).take 5) c.val).take 5 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5 := da
  have q17 : (rows.getD (base+17) []).take 4=row17 V a b c d := by
    change (rows.getD (base+17) []).take 4=
      (step 16 ((rows.getD (base+16) []).take 5) d.val).take 4 at e16
    simpa only [q16,row17] using e16
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  let e0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4
  have eb : e0≤1 := ports17.2.2.2.2.1 4
  let E : Fin 2 := ⟨e0,by omega⟩
  have ecut : E.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4 := rfl
  have rec13 := highCarryAt_eq (rows.getD (base+13) [])
    (scalarCarry (base+13)) 4 (by rw [len13]; omega)
  rw [←acut] at rec13
  have gate13 : (V.val+a.val)/10=k.val := rec13.symm.trans ka.symm
  have rec15 := highCarryAt_eq (rows.getD (base+15) [])
    (scalarCarry (base+15)) 4 (by rw [len15]; omega)
  rw [←ccut] at rec15
  have gate15 : ((row15 V a b).getD 4 0+c.val)/10=1 := by
    rw [←q15,take_getD _ 5 4 (by decide)]
    exact rec15.symm.trans h15
  have cover17 : Terminal17LowFourth.FourthCover k.val
      ((row17 V a b c d).getD 3 0) E.val := by
    rw [←q17,take_getD _ 4 3 (by decide)]
    exact Terminal17LowFourth.caps_phase17_low_fourth_cover
      width rows hc base hb (by omega) k q17triple h17
  have result := certificate k V a b c d E gate13 gate15 cover17
  refine ⟨k,V,a,b,c,d,E,ka,rfl,acut,bcut,ccut,dcut,ecut,q13,?_⟩
  simpa only [q14,q15,q16,q17] using result

theorem caps_phase13_low_fifth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    FifthCover (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
      ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  obtain ⟨k,v,a,b,c,d,e,ka,vv,aa,_ba,_ca,_da,_ea,_q13,p⟩ :=
    caps_phase13_low_fifth_profile width rows hc base hb hw k11 hentry
  simpa only [ka,vv,aa] using profile_cover k.val v.val a.val b.val c.val d.val e.val _ _ _ _ p

#print axioms caps_phase13_low_fifth_profile
#print axioms caps_phase13_low_fifth_cover
end W20ScalarT240.Terminal13LowFifth
