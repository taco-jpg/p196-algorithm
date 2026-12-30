import P196.W20ScalarT240.Terminal13FifteenFourteenColumnAlgebra
import P196.W20ScalarT240.Terminal13FifteenSeventhActual
import P196.W20ScalarT240.Terminal13FifteenWidthNine
import P196.W20ScalarT240.Terminal17FifteenMiddleActual

namespace W20ScalarT240.Terminal13FifteenFourteenColumn
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤21) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) : (value+newCut)/10=oldCut := by
  have link := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at link
  exact link.symm

private theorem selected_fourteen (r c u v : Nat)
    (p : Terminal13FifteenSeventh.LateSelection r c u v) (hv : v=14) :
    r=7 ∧ c=1 := by
  rcases p with h | h
  · exact ⟨h.1,h.2.1⟩
  · have impossible : False := by omega
    exact impossible.elim

/-- The incoming phase15/16 depth8 cuts and outgoing phase17..20 depth7
cuts are independent actual suffixes. The identical row17 joins them. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z y : Fin 19) (u v a b c d e : Fin 2) : Prop where
  earlier : ∃ i : Fin 2, ∃ Y : Fin 19, ∃ E B C D : Fin 2,
    Terminal13FifteenSeventh.ActualProfile rows base i Y E B C D
  width_nine : 9≤width
  zval : z.val=(rows.getD (base+15) []).getD 7 0
  yval : y.val=(rows.getD (base+17) []).getD 6 0
  ucut : u.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8
  vcut : v.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  q15 : (rows.getD (base+15) []).take 8=[8,11,6,11,13,13,7,z.val]
  q16 : (rows.getD (base+16) []).take 8=incoming16 z u
  from16 : (rows.getD (base+17) []).take 7=incoming17 z u v
  q17 : (rows.getD (base+17) []).take 7=[10,7,8,11,15,14,y.val]
  q18 : (rows.getD (base+18) []).take 7=row18 y a
  q19 : (rows.getD (base+19) []).take 7=row19 y a b
  q20 : (rows.getD (base+20) []).take 7=row20 y a b c
  q21 : (rows.getD (base+21) []).take 6=row21 y a b c d
  cut15seven : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=1
  cut17six : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1
  cut19six : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1
  cut20six : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0
  value21five : (rows.getD (base+21) []).getD 4 0=3
  cut21five : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1
  cut23five : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1
  gate15 : (z.val+u.val)/10=1
  upper : y.val≤15
  gate17 : (y.val+a.val)/10=1
  gate19 : ((row19 y a b).getD 6 0+c.val)/10=1
  gate20 : ((row20 y a b c).getD 6 0+d.val)/10=0
  gate21 : ((row21 y a b c d).getD 5 0+e.val)/10=1
  selected : Profile y.val a.val c.val d.val e.val
    ((rows.getD (base+18) []).take 7) ((rows.getD (base+19) []).take 7)
    ((rows.getD (base+20) []).take 7) ((rows.getD (base+21) []).take 6)

theorem caps_low11_high13_fifteen_fourteen_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ z y : Fin 19, ∃ u v a b c d e : Fin 2,
      ActualProfile width rows base z y u v a b c d e := by
  have hw9 := Terminal13FifteenSource.caps_low11_high13_fifteen_width_nine
    width rows hc base hb k11 hentry h13one hv
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) hw9
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤9) hw9
  obtain ⟨i,Y,E,B,C,D,prior⟩ :=
    Terminal13FifteenSeventh.caps_low11_high13_fifteen_seventh_profile
      width rows hc base hb k11 hentry h13one hv
  have early := Terminal13FifteenSeventh.early_rows_lower i Y E B prior.gate13
  have fixed := selected_fourteen _ _ _ _ prior.selected hx
  have value15 : (rows.getD (base+15) []).getD 6 0=
      (Terminal13FifteenSeventh.row15 i Y E B).getD 6 0 :=
    take_value _ _ 7 6 (by decide) prior.q15
  have computed7 : (Terminal13FifteenSeventh.row15 i Y E B).getD 6 0=7 :=
    value15.symm.trans fixed.1
  have q15seven : (rows.getD (base+15) []).take 7=[8,11,6,11,13,13,7] := by
    calc
      _ = Terminal13FifteenSeventh.row15 i Y E B := prior.q15
      _ = [8,11,6,11,13,13,7] := by simpa only [computed7] using early.1
  have value17 : (rows.getD (base+17) []).getD 5 0=
      Terminal13FifteenSeventh.next17
        ((Terminal13FifteenSeventh.row15 i Y E B).getD 6 0) C.val D.val :=
    take_value _ _ 6 5 (by decide) prior.q17
  have computed14 : Terminal13FifteenSeventh.next17
      ((Terminal13FifteenSeventh.row15 i Y E B).getD 6 0) C.val D.val=14 :=
    value17.symm.trans hx
  have q17six : (rows.getD (base+17) []).take 6=[10,7,8,11,15,14] := by
    simpa only [computed14] using prior.q17
  have q21four := Terminal13FifteenSeventh.caps_low11_high13_fifteen_middle_route
    width rows hc base hb k11 hentry h13one hv
  have fourth21 : (rows.getD (base+21) []).getD 3 0=7 :=
    take_value _ _ 4 3 (by decide) q21four
  have middle := Terminal17FifteenMiddle.caps_low11_high13_fifteen_middle_fourteen
    width rows hc base hb k11 hentry h13one hv fourth21 hx

  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc _ (phase_lt base 15 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc _ (phase_lt base 17 hb (by decide)))
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc _ (phase_lt base 19 hb (by decide)))
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc _ (phase_lt base 20 hb (by decide)))
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  let valueZ := (rows.getD (base+15) []).getD 7 0
  have q15raw : (rows.getD (base+15) []).take 8=[8,11,6,11,13,13,7,valueZ] := by
    calc
      _ = (rows.getD (base+15) []).take 7 ++ [valueZ] :=
        take_succ_getD _ 7 (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      _ = [8,11,6,11,13,13,7,valueZ] :=
        congrArg (fun q : List Nat => q ++ [valueZ]) q15seven
  have boundZ : valueZ≤18 := ports15.2.2.1 valueZ
    (List.mem_of_mem_take (by rw [q15raw]; simp))
  let z : Fin 19 := ⟨valueZ,Nat.lt_succ_of_le boundZ⟩
  have q15 : (rows.getD (base+15) []).take 8=[8,11,6,11,13,13,7,z.val] := q15raw
  obtain ⟨u,uraw,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 8 (by decide) hw8 8 (by decide)
  have ucut : u.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8 := uraw
  have q16 : (rows.getD (base+16) []).take 8=incoming16 z u := by
    change (rows.getD (base+16) []).take 8=
      (step 15 ((rows.getD (base+15) []).take 8) u.val).take 8 at e15
    rw [q15] at e15
    exact e15
  obtain ⟨v,vraw,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 8 (by decide) hw8 7 (by decide)
  have vcut : v.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 := vraw
  have from16 : (rows.getD (base+17) []).take 7=incoming17 z u v := by
    change (rows.getD (base+17) []).take 7=
      (step 16 ((rows.getD (base+16) []).take 8) v.val).take 7 at e16
    rw [q16] at e16
    exact e16
  have gate15 : (z.val+u.val)/10=1 :=
    carry_gate _ _ 7 1 u.val z.val
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      fixed.2 ucut.symm rfl

  let valueY := (rows.getD (base+17) []).getD 6 0
  have q17raw : (rows.getD (base+17) []).take 7=[10,7,8,11,15,14,valueY] := by
    calc
      _ = (rows.getD (base+17) []).take 6 ++ [valueY] :=
        take_succ_getD _ 6 (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      _ = [10,7,8,11,15,14,valueY] :=
        congrArg (fun q : List Nat => q ++ [valueY]) q17six
  have boundY : valueY≤18 := ports17.2.2.1 valueY
    (List.mem_of_mem_take (by rw [q17raw]; simp))
  let y : Fin 19 := ⟨valueY,Nat.lt_succ_of_le boundY⟩
  have q17 : (rows.getD (base+17) []).take 7=[10,7,8,11,15,14,y.val] := q17raw
  have from16value : (rows.getD (base+17) []).getD 6 0=(incoming17 z u v).getD 6 0 :=
    take_value _ _ 7 6 (by decide) from16
  have upper : y.val≤15 := by
    change (rows.getD (base+17) []).getD 6 0≤15
    rw [from16value]
    exact incoming_upper z u v gate15

  obtain ⟨a,araw,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw7 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := araw
  have q18 : (rows.getD (base+18) []).take 7=row18 y a := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) a.val).take 7 at e17
    rw [q17] at e17
    exact e17
  obtain ⟨b,braw,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7 := braw
  have q19 : (rows.getD (base+19) []).take 7=row19 y a b := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) b.val).take 7 at e18
    rw [q18] at e18
    exact e18
  obtain ⟨c,craw,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw7 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 := craw
  have q20 : (rows.getD (base+20) []).take 7=row20 y a b c := by
    change (rows.getD (base+20) []).take 7=
      (step 19 ((rows.getD (base+19) []).take 7) c.val).take 7 at e19
    rw [q19] at e19
    exact e19
  obtain ⟨d,draw,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7 := draw
  have q21 : (rows.getD (base+21) []).take 6=row21 y a b c d := by
    change (rows.getD (base+21) []).take 6=
      (step 20 ((rows.getD (base+20) []).take 7) d.val).take 6 at e20
    rw [q20] at e20
    exact e20
  let inward := highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  have boundE : inward≤1 := ports21.2.2.2.2.1 6
  let e : Fin 2 := ⟨inward,Nat.lt_succ_of_le boundE⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := rfl

  have gate17 : (y.val+a.val)/10=1 :=
    carry_gate _ _ 6 1 a.val y.val
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      middle.1 acut.symm rfl
  have gate19 : ((row19 y a b).getD 6 0+c.val)/10=1 :=
    carry_gate _ _ 6 1 c.val _
      (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      middle.2.1 ccut.symm (take_value _ _ 7 6 (by decide) q19)
  have gate20 : ((row20 y a b c).getD 6 0+d.val)/10=0 :=
    carry_gate _ _ 6 0 d.val _
      (by rw [ports20.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      middle.2.2.1 dcut.symm (take_value _ _ 7 6 (by decide) q20)
  have gate21 : ((row21 y a b c d).getD 5 0+e.val)/10=1 :=
    carry_gate _ _ 5 1 e.val _
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide) hw6)
      middle.2.2.2.2.1 ecut.symm (take_value _ _ 6 5 (by decide) q21)
  have computed := certificate y a b c d e upper gate17 gate19 gate20 gate21
  have selected : Profile y.val a.val c.val d.val e.val
      ((rows.getD (base+18) []).take 7) ((rows.getD (base+19) []).take 7)
      ((rows.getD (base+20) []).take 7) ((rows.getD (base+21) []).take 6) := by
    rw [q18,q19,q20,q21]
    exact computed
  refine ⟨z,y,u,v,a,b,c,d,e,?_⟩
  exact {
    earlier := ⟨i,Y,E,B,C,D,prior⟩
    width_nine := hw9
    zval := rfl
    yval := rfl
    ucut := ucut
    vcut := vcut
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q15 := q15
    q16 := q16
    from16 := from16
    q17 := q17
    q18 := q18
    q19 := q19
    q20 := q20
    q21 := q21
    cut15seven := fixed.2
    cut17six := middle.1
    cut19six := middle.2.1
    cut20six := middle.2.2.1
    value21five := middle.2.2.2.1
    cut21five := middle.2.2.2.2.1
    cut23five := middle.2.2.2.2.2
    gate15 := gate15
    upper := upper
    gate17 := gate17
    gate19 := gate19
    gate20 := gate20
    gate21 := gate21
    selected := selected
  }

theorem caps_low11_high13_fifteen_fourteen_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    Profile ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7)
      (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6)
      ((rows.getD (base+18) []).take 7) ((rows.getD (base+19) []).take 7)
      ((rows.getD (base+20) []).take 7) ((rows.getD (base+21) []).take 6) := by
  obtain ⟨z,y,u,v,a,b,c,d,e,p⟩ :=
    caps_low11_high13_fifteen_fourteen_column_profile width rows hc base hb
      k11 hentry h13one hv hx
  simpa only [p.yval,p.acut,p.ccut,p.dcut,p.ecut] using p.selected

theorem caps_low11_high13_fifteen_fourteen_phase21
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    (rows.getD (base+21) []).take 6=[9,5,13,7,3,9] := by
  obtain ⟨_,_,_,_,_,_,_,_,q21⟩ :=
    caps_low11_high13_fifteen_fourteen_columns width rows hc base hb
      k11 hentry h13one hv hx
  exact q21

#print axioms caps_low11_high13_fifteen_fourteen_column_profile
#print axioms caps_low11_high13_fifteen_fourteen_columns
#print axioms caps_low11_high13_fifteen_fourteen_phase21
end W20ScalarT240.Terminal13FifteenFourteenColumn
