import P196.W20ScalarT240.Terminal11ZeroFiveFifthAlgebra
import P196.W20ScalarT240.Terminal11ZeroFiveClosed
import P196.W20ScalarT240.Terminal13LowFourthActual

namespace W20ScalarT240.Terminal11ZeroFiveFifth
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

private theorem actual_offset
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ j : Fin 3,
      (rows.getD (base+11) []).take 4=[1,7,5*k.val,10*(1-k.val)+offset j] ∧
      highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=
        (if j.val=1 then 1 else 0) ∧
      (rows.getD (base+13) []).take 3=[8,6,if j.val=0 then 1 else 6] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=
        (if j.val=0 then 1 else 0) := by
  obtain ⟨x,a,b,c,_xx,aa,_ba,ca,q11,p⟩ :=
    Terminal11ZeroFiveFourth.caps_phase11_zero_five_fourth_profile
      width rows hc base hb hw k hentry
  rcases p with p | p | p | p | p | p | p
  · rcases p with ⟨hk,hx,ha,hc3,_q12,q13⟩
    refine ⟨0,?_,aa.symm.trans ha,q13,ca.symm.trans hc3⟩
    simpa [offset,hk,hx] using q11

  · rcases p with ⟨hk,hx,ha,hc3,_q12,q13⟩
    refine ⟨1,?_,aa.symm.trans ha,q13,ca.symm.trans hc3⟩
    simpa [offset,hk,hx] using q11
  · rcases p with ⟨hk,hx,ha,hc3,_q12,q13⟩
    refine ⟨2,?_,aa.symm.trans ha,q13,ca.symm.trans hc3⟩
    simpa [offset,hk,hx] using q11
  · rcases p with ⟨hk,hx,ha,hc3,_q12,q13⟩
    refine ⟨0,?_,aa.symm.trans ha,q13,ca.symm.trans hc3⟩
    simpa [offset,hk,hx] using q11
  · rcases p with ⟨hk,hx,ha,hc3,_q12,q13⟩
    refine ⟨1,?_,aa.symm.trans ha,q13,ca.symm.trans hc3⟩
    simpa [offset,hk,hx] using q11
  · rcases p with ⟨hk,hx,_ha,_hb,_hc3,_q12,_q13⟩
    exact False.elim (Terminal11ZeroFiveClosed.caps_phase11_1754_excluded
      width rows hc base hb (by simpa only [hk,hx] using q11))
  · rcases p with ⟨hk,hx,ha,hc3,_q12,q13⟩
    refine ⟨2,?_,aa.symm.trans ha,q13,ca.symm.trans hc3⟩
    simpa [offset,hk,hx] using q11

theorem caps_phase11_zero_five_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ j : Fin 3, ∃ y : Fin 19, ∃ a b c d : Fin 2,
      y.val=(rows.getD (base+11) []).getD 4 0 ∧
      a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 5 ∧
      b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 5 ∧
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 ∧
      d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 4 ∧
      (rows.getD (base+11) []).take 5=[1,7,5*k.val,10*(1-k.val)+offset j,y.val] ∧
      highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=
        (if j.val=1 then 1 else 0) ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=
        (if j.val=0 then 1 else 0) ∧
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3=
        (((rows.getD (base+14) []).take 4).getD 3 0+d.val)/10 ∧
      Profile k.val j.val y.val a.val b.val c.val d.val
        ((rows.getD (base+12) []).take 5) ((rows.getD (base+13) []).take 4)
        ((rows.getD (base+14) []).take 4) ((rows.getD (base+15) []).take 4) := by
  have hw4 : 4≤width := by omega
  obtain ⟨j,q11four,h11,q13triple,h13⟩ := actual_offset width rows hc base hb hw4 k hentry
  have len11 := row_length width rows hc (base+11) (by omega)
  have len13 := row_length width rows hc (base+13) (by omega)
  have len14 := row_length width rows hc (base+14) (by omega)
  let y := (rows.getD (base+11) []).getD 4 0
  have q11 : (rows.getD (base+11) []).take 5=[1,7,5*k.val,10*(1-k.val)+offset j,y] := by
    rw [take_five_from_four _ (by rw [len11]; exact hw),q11four]
    rfl
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have yb : y≤18 := ports11.2.2.1 y (List.mem_of_mem_take (by rw [q11]; simp))
  let Y : Fin 19 := ⟨y,by omega⟩
  obtain ⟨a,aa,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 5 := aa
  have q12 : (rows.getD (base+12) []).take 5=row12 k j Y a := by
    change (rows.getD (base+12) []).take 5=
      (step 11 ((rows.getD (base+11) []).take 5) a.val).take 5 at e11
    simpa only [q11,row12] using e11
  obtain ⟨b,ba,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 5 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 5 := ba
  have q13 : (rows.getD (base+13) []).take 4=row13 k j Y a b := by
    change (rows.getD (base+13) []).take 4=
      (step 12 ((rows.getD (base+12) []).take 5) b.val).take 4 at e12
    simpa only [q12,row13] using e12
  obtain ⟨c,ca,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 4 (by decide) hw4 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 := ca
  have q14 : (rows.getD (base+14) []).take 4=row14 k j Y a b c := by
    change (rows.getD (base+14) []).take 4=
      (step 13 ((rows.getD (base+13) []).take 4) c.val).take 4 at e13
    simpa only [q13,row14] using e13
  obtain ⟨d,da,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 4 (by decide) hw4 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 4 := da
  have q15 : (rows.getD (base+15) []).take 4=row15 k j Y a b c d := by
    change (rows.getD (base+15) []).take 4=
      (step 14 ((rows.getD (base+14) []).take 4) d.val).take 4 at e14
    simpa only [q14,row15] using e14
  have rec11 := highCarryAt_eq (rows.getD (base+11) [])
    (scalarCarry (base+11)) 4 (by rw [len11]; omega)
  rw [←acut] at rec11
  have gate11 : (Y.val+a.val)/10=(if j.val=1 then 1 else 0) := rec11.symm.trans h11
  have third13 : (row13 k j Y a b).getD 2 0=(if j.val=0 then 1 else 6) := by
    rw [←q13,take_getD _ 4 2 (by decide)]
    have h := congrArg (fun q : List Nat => q.getD 2 0) q13triple
    simpa only [take_getD _ 3 2 (by decide)] using h
  have rec13 := highCarryAt_eq (rows.getD (base+13) [])
    (scalarCarry (base+13)) 3 (by rw [len13]; omega)
  rw [←ccut] at rec13
  have gate13 : ((row13 k j Y a b).getD 3 0+c.val)/10=(if j.val=0 then 1 else 0) := by
    rw [←q13,take_getD _ 4 3 (by decide)]
    exact rec13.symm.trans h13
  have future := Terminal13LowFourth.caps_phase15_low11_future width rows hc base hb hw4 k hentry
  have target15 : row15 k j Y a b c d=[8,11,6,10] ∨
      row15 k j Y a b c d=[8,11,6,11] := by
    rw [←q15]
    rcases future.2 with low | high
    · exact Or.inl low.1
    · exact Or.inr high.1
  have result := certificate k j Y a b c d gate11 third13 gate13 target15
  have rec14 := highCarryAt_eq (rows.getD (base+14) [])
    (scalarCarry (base+14)) 3 (by rw [len14]; omega)
  rw [←dcut] at rec14
  refine ⟨j,Y,a,b,c,d,rfl,acut,bcut,ccut,dcut,q11,h11,h13,?_,?_⟩
  · rw [take_getD _ 4 3 (by decide)]
    exact rec14
  · simpa only [q12,q13,q14,q15] using result

theorem caps_phase11_low_fourth_offset_nonzero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    (rows.getD (base+11) []).getD 3 0=10*(1-k.val)+2 ∨
    (rows.getD (base+11) []).getD 3 0=10*(1-k.val)+7 := by
  obtain ⟨j,y,a,b,c,d,_yy,_aa,_ba,_ca,_da,q11,_h11,_h13,_h14,p⟩ :=
    caps_phase11_zero_five_fifth_profile width rows hc base hb hw k hentry
  have selected := profile_offset_nonzero k.val j.val y.val a.val b.val c.val d.val _ _ _ _ p
  have fourth := congrArg (fun q : List Nat => q.getD 3 0) q11
  dsimp only at fourth
  rw [take_getD _ 5 3 (by decide)] at fourth
  rcases selected with j1 | j2
  · exact Or.inl (by simpa [offset,j1] using fourth)
  · exact Or.inr (by simpa [offset,j2] using fourth)

#print axioms caps_phase11_zero_five_fifth_profile
#print axioms caps_phase11_low_fourth_offset_nonzero
end W20ScalarT240.Terminal11ZeroFiveFifth


