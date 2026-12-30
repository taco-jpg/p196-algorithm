import P196.W20ScalarT240.Terminal11ZeroFiveFourthAlgebra
import P196.W20ScalarT240.Terminal15LowClosed

namespace W20ScalarT240.Terminal11ZeroFiveFourth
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

private theorem low_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=1-k.val ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 2=0 ∧
    (rows.getD (base+13) []).take 2=[8,6] ∧
    (rows.getD (base+15) []).take 2=[8,11] := by
  have hw := caps_width_three width rows hc
  have kb := k.isLt
  obtain ⟨_nb,a,b,c,d,e,f,s,u,v,w,z,_ab,_bb,_cb,_db,_eb,_fb,
    aa,_ba,ca,_da,_ea,_fa,_trace,profile,_q12,q13,_q14,q15,_q16,_q17⟩ :=
    Terminal11SevenFuture.caps_phase11_17_future_profile width rows hc base hb hw (5*k.val) hentry
  rcases profile with low | high
  · rcases low with ⟨na,c0,_e0,u6,_v12,w11,_z2⟩
    have av : a=1-k.val := by rcases na with na | na <;> omega
    exact ⟨aa.symm.trans av,ca.symm.trans c0,
      by simpa only [u6] using q13,by simpa only [w11] using q15⟩
  · rcases high.1 with one | six <;> omega

theorem caps_phase13_low_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ r : Fin 19, ∃ c d : Fin 2,
      r.val=(rows.getD (base+13) []).getD 2 0 ∧
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3 ∧
      d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3 ∧
      (rows.getD (base+13) []).take 3=[8,6,r.val] ∧
      ThirteenProfile r.val c.val ((rows.getD (base+14) []).take 3) ∧
      (rows.getD (base+15) []).take 3=[8,11,6] ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=1 := by
  have hw := caps_width_three width rows hc
  obtain ⟨_h11,h13,pair13,pair15⟩ := low_pairs width rows hc base hb k hentry
  have future := Terminal15LowClosed.caps_phase15_eleven_six width rows hc base hb pair15
  have len13 := row_length width rows hc (base+13) (by omega)
  have len15 := row_length width rows hc (base+15) (by omega)
  let r := (rows.getD (base+13) []).getD 2 0
  have q13 : (rows.getD (base+13) []).take 3=[8,6,r] := by
    rw [take_three_from_pair _ (by rw [len13]; exact hw),pair13]
    rfl
  have q15 : (rows.getD (base+15) []).take 3=[8,11,6] := by
    rw [take_three_from_pair _ (by rw [len15]; exact hw),pair15,future.1]
    rfl
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have rb : r≤18 := ports13.2.2.1 r (List.mem_of_mem_take (by rw [q13]; simp))
  let R : Fin 19 := ⟨r,by omega⟩
  obtain ⟨c,ca,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3 := ca
  have q14 : (rows.getD (base+14) []).take 3=row14 R c := by
    change (rows.getD (base+14) []).take 3=
      (step 13 ((rows.getD (base+13) []).take 3) c.val).take 3 at e13
    simpa only [q13,row14] using e13
  obtain ⟨d,da,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 3 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3 := da
  have q15step : (rows.getD (base+15) []).take 3=row15 R c d := by
    change (rows.getD (base+15) []).take 3=
      (step 14 ((rows.getD (base+14) []).take 3) d.val).take 3 at e14
    simpa only [q14,row15] using e14
  have rec13 := highCarryAt_eq (rows.getD (base+13) [])
    (scalarCarry (base+13)) 2 (by rw [len13]; omega)
  rw [←ccut] at rec13
  have gate : (R.val+c.val)/10=0 := rec13.symm.trans h13
  have result := predecessor13 R c d gate (q15step.symm.trans q15)
  refine ⟨R,c,d,rfl,ccut,dcut,q13,?_,q15,future.2.1⟩
  simpa only [q14] using result

theorem caps_phase11_zero_five_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ x : Fin 19, ∃ a b c : Fin 2,
      x.val=(rows.getD (base+11) []).getD 3 0 ∧
      a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4 ∧
      b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 4 ∧
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3 ∧
      (rows.getD (base+11) []).take 4=[1,7,5*k.val,x.val] ∧
      FourthProfile k.val x.val a.val b.val c.val
        ((rows.getD (base+12) []).take 4) ((rows.getD (base+13) []).take 3) := by
  obtain ⟨r,c,_d,_rr,ccut,_dcut,q13,profile13,_q15,_h15⟩ :=
    caps_phase13_low_profile width rows hc base hb k hentry
  have h11 := (low_pairs width rows hc base hb k hentry).1
  have len11 := row_length width rows hc (base+11) (by omega)
  let x := (rows.getD (base+11) []).getD 3 0
  have q11 : (rows.getD (base+11) []).take 4=[1,7,5*k.val,x] := by
    rw [take_four_from_triple _ (by rw [len11]; exact hw),hentry]
    rfl
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have xb : x≤18 := ports11.2.2.1 x (List.mem_of_mem_take (by rw [q11]; simp))
  let X : Fin 19 := ⟨x,by omega⟩
  obtain ⟨a,aa,e11⟩ := caps_forward_prefix width rows hc base hb
    11 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4 := aa
  have q12 : (rows.getD (base+12) []).take 4=row12 k X a := by
    change (rows.getD (base+12) []).take 4=
      (step 11 ((rows.getD (base+11) []).take 4) a.val).take 4 at e11
    simpa only [q11,row12] using e11
  obtain ⟨b,ba,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 4 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 4 := ba
  have q13step : (rows.getD (base+13) []).take 3=row13 k X a b := by
    change (rows.getD (base+13) []).take 3=
      (step 12 ((rows.getD (base+12) []).take 4) b.val).take 3 at e12
    simpa only [q12,row13] using e12
  have rec11 := highCarryAt_eq (rows.getD (base+11) [])
    (scalarCarry (base+11)) 3 (by rw [len11]; omega)
  rw [←acut] at rec11
  have gate : (X.val+a.val)/10=1-k.val := rec11.symm.trans h11
  have selected : (row13 k X a b=[8,6,1] ∧ c.val=1) ∨
      (row13 k X a b=[8,6,6] ∧ c.val=0) := by
    rw [←q13step]
    rcases profile13 with low | high
    · exact Or.inl ⟨by simpa only [low.1] using q13,low.2.1⟩
    · exact Or.inr ⟨by simpa only [high.1] using q13,high.2.1⟩
  have result := predecessor11 k X a b c gate selected
  refine ⟨X,a,b,c,rfl,acut,bcut,ccut,q11,?_⟩
  simpa only [q12,q13step] using result

theorem caps_phase11_zero_five_fourth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    (k.val=0 ∧
      ((rows.getD (base+11) []).getD 3 0=10 ∨
       (rows.getD (base+11) []).getD 3 0=12 ∨
       (rows.getD (base+11) []).getD 3 0=17)) ∨
    (k.val=1 ∧
      ((rows.getD (base+11) []).getD 3 0=0 ∨
       (rows.getD (base+11) []).getD 3 0=2 ∨
       (rows.getD (base+11) []).getD 3 0=4 ∨
       (rows.getD (base+11) []).getD 3 0=7)) := by
  obtain ⟨x,a,b,c,xx,_aa,_ba,_ca,_q11,h⟩ :=
    caps_phase11_zero_five_fourth_profile width rows hc base hb hw k hentry
  simpa only [xx] using profile_cover k.val x.val a.val b.val c.val _ _ h

#print axioms caps_phase13_low_profile
#print axioms caps_phase11_zero_five_fourth_profile
#print axioms caps_phase11_zero_five_fourth_cover
end W20ScalarT240.Terminal11ZeroFiveFourth
