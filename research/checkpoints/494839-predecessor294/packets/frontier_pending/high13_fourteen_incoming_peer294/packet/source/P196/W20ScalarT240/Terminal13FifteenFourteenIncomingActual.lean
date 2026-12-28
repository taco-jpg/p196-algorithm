import P196.W20ScalarT240.Terminal13FifteenFourteenIncomingAlgebra
import P196.W20ScalarT240.Terminal13FifteenFourteenColumnActual
import P196.W20ScalarT240.Terminal11LowSixthActual
import P196.W20ScalarT240.Terminal13FifteenSourceActual

namespace W20ScalarT240.Terminal13FifteenFourteenIncoming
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

private theorem extend_five (q : List Nat) (hq : 8≤q.length) :
    q.take 8=q.take 5 ++ [q.getD 5 0,q.getD 6 0,q.getD 7 0] := by
  have t5 := take_succ_getD q 5 (by omega)
  have t6 := take_succ_getD q 6 (by omega)
  have t7 := take_succ_getD q 7 (by omega)
  rw [t6,t5] at t7
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using t7

private theorem source_fourteen (x y e b r c u v : Nat)
    (p : Terminal13FifteenSource.SourceSelection x y e b r c u v)
    (hv : v=14) : x=18 ∧ (y=4 ∨ y=9) ∧ e=0 ∧ b=0 := by
  rcases p with low | high
  · have impossible : False := by omega
    exact impossible.elim
  · refine ⟨high.1,high.2.1,high.2.2.1,?_⟩
    have last := high.2.2.2.2.2.2
    omega

private theorem seven_only (x : Nat) (lower : 8≤x)
    (cover : x=4 ∨ x=9) : x=9 := by omega

private theorem source_shape (k j y a : Nat) (q : List Nat)
    (h : Terminal11ZeroFiveFifthClosed.SourceCase k j y a q) :
    ∃ J I : Fin 2, q=[3,14,1+9*k,5+9*J.val,3+9*I.val] := by
  rcases h with h | h | h | h
  · exact ⟨0,0,h.2.2.2⟩
  · exact ⟨0,1,h.2.2.2⟩
  · exact ⟨1,0,h.2.2.2⟩
  · exact ⟨1,1,h.2.2.2⟩

private theorem tail_sixth_cover (k j b c : Nat) (q12 q13 : List Nat)
    (p : Terminal11LowSixth.HighTailProfile k j b c q12 q13) :
    q12.getD 5 0=9 ∨ q12.getD 5 0=18 := by
  rcases p with p | p | p
  · rw [p.1]
    exact Or.inl rfl
  · rw [p.1]
    exact Or.inl rfl
  · rw [p.1]
    exact Or.inr rfl

/-- The three phase12 suffixes belong to one moving edge, independently
of the retained phase15/16 suffixes in the later column profile. -/
structure IncomingActualProfile (rows : List (List Nat)) (base : Nat)
    (k J I T : Fin 2) (Q R : Fin 19) (B C D : Fin 2) : Prop where
  qval : Q.val=(rows.getD (base+12) []).getD 6 0
  rval : R.val=(rows.getD (base+12) []).getD 7 0
  pval : (rows.getD (base+12) []).getD 5 0=9+9*T.val
  bcut : B.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6
  ccut : C.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7
  dcut : D.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8
  q12 : (rows.getD (base+12) []).take 8=
    Terminal13SevenNineIncoming.source12 k J I (9+9*T.val) Q.val R.val
  q13 : (rows.getD (base+13) []).take 7=
    Terminal13SevenNineIncoming.image13 k J I (9+9*T.val) Q.val R.val D.val
  gate6 : B.val=(Q.val+C.val)/10
  gate7 : C.val=(R.val+D.val)/10
  six13 : (rows.getD (base+13) []).getD 5 0=18
  seven13 : (rows.getD (base+13) []).getD 6 0=9
  cut13seven : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=0
  cut14seven : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=0

theorem caps_low11_high13_fifteen_fourteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ J I T : Fin 2, ∃ Q R : Fin 19, ∃ B C D : Fin 2,
      IncomingActualProfile rows base k11 J I T Q R B C D := by
  have hw9 := Terminal13FifteenSource.caps_low11_high13_fifteen_width_nine
    width rows hc base hb k11 hentry h13one hv
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤9) hw9
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤9) hw9
  have src := source_fourteen _ _ _ _ _ _ _ _
    (Terminal13FifteenSource.caps_low11_high13_fifteen_source_cases
      width rows hc base hb k11 hentry h13one hv) hx
  obtain ⟨j,y,a0,b0,c0,d0,_yv,_aa,_ba,_ca,_da,_q11,_h11,_h13,
      old,_q13,_q14,_q15,_h14⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile
      width rows hc base hb hw5 k11 hentry
  obtain ⟨J,I,q12five⟩ := source_shape k11.val j.val y.val a0.val
    ((rows.getD (base+12) []).take 5) old
  obtain ⟨j4,z11,a11,b12,c13,_q11six,_z11v,_a11c,_b12c,_c13c,high⟩ :=
    Terminal11LowSixth.caps_low11_sixth_high_profile
      width rows hc base hb hw6 k11 hentry h13one
  have psix := tail_sixth_cover k11.val j4.val b12.val c13.val _ _ high.2
  have value6 : ((rows.getD (base+12) []).take 6).getD 5 0=
      (rows.getD (base+12) []).getD 5 0 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 5<6 from by decide,↓reduceIte]
  rw [value6] at psix
  obtain ⟨T,pval⟩ : ∃ T : Fin 2,
      (rows.getD (base+12) []).getD 5 0=9+9*T.val := by
    rcases psix with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc _ (phase_lt base 12 hb (by decide)))
  let q0 := (rows.getD (base+12) []).getD 6 0
  let r0 := (rows.getD (base+12) []).getD 7 0
  have q12raw : (rows.getD (base+12) []).take 8=
      Terminal13SevenNineIncoming.source12 k11 J I (9+9*T.val) q0 r0 := by
    simpa only [q12five,pval,Terminal13SevenNineIncoming.source12] using
      (extend_five (rows.getD (base+12) []) (by rw [ports.1]; exact hw8))
  have qb : q0≤18 := ports.2.2.1 q0
    (List.mem_of_mem_take (by rw [q12raw]; simp [Terminal13SevenNineIncoming.source12]))
  have rb : r0≤18 := ports.2.2.1 r0
    (List.mem_of_mem_take (by rw [q12raw]; simp [Terminal13SevenNineIncoming.source12]))
  let Q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  let R : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q12 : (rows.getD (base+12) []).take 8=
      Terminal13SevenNineIncoming.source12 k11 J I (9+9*T.val) Q.val R.val := q12raw
  let B : Fin 2 := ⟨highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 6,Nat.lt_succ_of_le (ports.2.2.2.2.1 6)⟩
  let C : Fin 2 := ⟨highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 7,Nat.lt_succ_of_le (ports.2.2.2.2.1 7)⟩
  have bcut : B.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 := rfl
  have ccut : C.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 := rfl
  obtain ⟨D,dd,e12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : D.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 := dd
  have q13 : (rows.getD (base+13) []).take 7=
      Terminal13SevenNineIncoming.image13 k11 J I (9+9*T.val) Q.val R.val D.val := by
    change (rows.getD (base+13) []).take 7=
      (step 12 ((rows.getD (base+12) []).take 8) D.val).take 7 at e12
    rw [q12] at e12
    exact e12
  have gate6 : B.val=(Q.val+C.val)/10 := by
    have rec6 := highCarryAt_eq (rows.getD (base+12) []) (scalarCarry (base+12)) 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
    rw [←bcut,←ccut] at rec6
    exact rec6
  have gate7 : C.val=(R.val+D.val)/10 := by
    have rec7 := highCarryAt_eq (rows.getD (base+12) []) (scalarCarry (base+12)) 7
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    rw [←ccut,←dcut] at rec7
    exact rec7
  have six : (Terminal13SevenNineIncoming.image13 k11 J I
      (9+9*T.val) Q.val R.val D.val).getD 5 0=18 :=
    (take_value _ _ 7 5 (by decide) q13).symm.trans src.1
  have lower : 8≤(rows.getD (base+13) []).getD 6 0 := by
    rw [take_value _ _ 7 6 (by decide) q13]
    exact incoming_seven_lower k11 J I T Q R B C D gate6 gate7 six
  have nine := seven_only _ lower src.2.1
  refine ⟨J,I,T,Q,R,B,C,D,?_⟩
  exact {
    qval := rfl
    rval := rfl
    pval := pval
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q12 := q12
    q13 := q13
    gate6 := gate6
    gate7 := gate7
    six13 := src.1
    seven13 := nine
    cut13seven := src.2.2.1
    cut14seven := src.2.2.2
  }

theorem caps_low11_high13_fifteen_fourteen_seventh_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    (rows.getD (base+13) []).getD 6 0=9 := by
  obtain ⟨J,I,T,Q,R,B,C,D,p⟩ :=
    caps_low11_high13_fifteen_fourteen_incoming_profile width rows hc base hb
      k11 hentry h13one hv hx
  exact p.seven13

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k11 : Fin 2) (x : Fin 19) (j a b : Fin 2) : Prop where
  prior : ∃ z y : Fin 19, ∃ u v A B C D E : Fin 2,
    Terminal13FifteenFourteenColumn.ActualProfile width rows base z y u v A B C D E
  incoming : ∃ J I T : Fin 2, ∃ Q R : Fin 19, ∃ B C D : Fin 2,
    IncomingActualProfile rows base k11 J I T Q R B C D
  width_nine : 9≤width
  xval : x.val=(rows.getD (base+13) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8
  q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,12,18,9,x.val]
  q14 : (rows.getD (base+14) []).take 8=row14 x a
  q15 : (rows.getD (base+15) []).take 8=row15 x a b
  cut13seven : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=0
  cut14seven : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=0
  cut15eight : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=j.val
  gate13 : (x.val+a.val)/10=0
  gate14 : ((row14 x a).getD 7 0+b.val)/10=0
  value15 : (row15 x a b).getD 7 0=13+4*j.val
  selected : Profile j.val x.val a.val
    ((rows.getD (base+14) []).take 8) ((rows.getD (base+15) []).take 8)

theorem caps_low11_high13_fifteen_fourteen_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ x : Fin 19, ∃ j a b : Fin 2, ActualProfile width rows base k11 x j a b := by
  obtain ⟨J,I,T,Q,R,B,C,D,incoming⟩ :=
    caps_low11_high13_fifteen_fourteen_incoming_profile width rows hc base hb
      k11 hentry h13one hv hx
  obtain ⟨z,y,u,v,A0,B0,C0,D0,E0,prior⟩ :=
    Terminal13FifteenFourteenColumn.caps_low11_high13_fifteen_fourteen_column_profile
      width rows hc base hb k11 hentry h13one hv hx
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) prior.width_nine
  have value17 : (rows.getD (base+17) []).getD 6 0=13 :=
    prior.yval.symm.trans prior.selected.1
  have image17 : (Terminal13FifteenFourteenColumn.incoming17 z u v).getD 6 0=13 :=
    (take_value _ _ 7 6 (by decide) prior.from16).symm.trans value17
  obtain ⟨j,zlink,ulink⟩ := incoming_fifteen_selection z u v prior.gate15 image17
  have cut15eight : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=j.val :=
    prior.ucut.symm.trans ulink
  have q13five := (Terminal13LowFifthEight.caps_low11_high13_twelve
    width rows hc base hb k11 hentry h13one).1
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc _ (phase_lt base 13 hb (by decide)))
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc _ (phase_lt base 14 hb (by decide)))
  let x0 := (rows.getD (base+13) []).getD 7 0
  have q13raw : (rows.getD (base+13) []).take 8=[8,6,6,8,12,18,9,x0] := by
    simpa only [q13five,incoming.six13,incoming.seven13] using
      (extend_five (rows.getD (base+13) []) (by rw [ports13.1]; exact hw8))
  have xb : x0≤18 := ports13.2.2.1 x0
    (List.mem_of_mem_take (by rw [q13raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,12,18,9,x.val] := q13raw
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8 := aa
  have q14 : (rows.getD (base+14) []).take 8=row14 x a := by
    change (rows.getD (base+14) []).take 8=
      (step 13 ((rows.getD (base+13) []).take 8) a.val).take 8 at e13
    rw [q13] at e13
    exact e13
  obtain ⟨b,bb,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8 := bb
  have q15 : (rows.getD (base+15) []).take 8=row15 x a b := by
    change (rows.getD (base+15) []).take 8=
      (step 14 ((rows.getD (base+14) []).take 8) b.val).take 8 at e14
    rw [q14] at e14
    exact e14
  have gate13 : (x.val+a.val)/10=0 :=
    carry_gate _ _ 7 0 a.val x.val
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
      incoming.cut13seven acut.symm rfl
  have gate14 : ((row14 x a).getD 7 0+b.val)/10=0 :=
    carry_gate _ _ 7 0 b.val _
      (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
      incoming.cut14seven bcut.symm (take_value _ _ 8 7 (by decide) q14)
  have value15 : (row15 x a b).getD 7 0=13+4*j.val :=
    (take_value _ _ 8 7 (by decide) q15).symm.trans (prior.zval.symm.trans zlink)
  have computed := predecessor_certificate j x a b gate13 gate14 value15
  have selected : Profile j.val x.val a.val
      ((rows.getD (base+14) []).take 8) ((rows.getD (base+15) []).take 8) := by
    rw [q14,q15]
    exact computed
  refine ⟨x,j,a,b,?_⟩
  exact {
    prior := ⟨z,y,u,v,A0,B0,C0,D0,E0,prior⟩
    incoming := ⟨J,I,T,Q,R,B,C,D,incoming⟩
    width_nine := prior.width_nine
    xval := rfl
    acut := acut
    bcut := bcut
    q13 := q13
    q14 := q14
    q15 := q15
    cut13seven := incoming.cut13seven
    cut14seven := incoming.cut14seven
    cut15eight := cut15eight
    gate13 := gate13
    gate14 := gate14
    value15 := value15
    selected := selected
  }

theorem caps_low11_high13_fifteen_fourteen_eighth_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ j : Fin 2,
      (rows.getD (base+13) []).take 8=[8,6,6,8,12,18,9,1+2*j.val] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0 ∧
      (rows.getD (base+14) []).take 8=[17,12,12,17,5,17,9,3+4*j.val] ∧
      (rows.getD (base+15) []).take 8=[8,11,6,11,13,13,7,13+4*j.val] ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=j.val := by
  obtain ⟨x,j,a,b,p⟩ := caps_low11_high13_fifteen_fourteen_eighth_profile
    width rows hc base hb k11 hentry h13one hv hx
  obtain ⟨xx,a0,q14,q15⟩ := p.selected
  refine ⟨j,?_,p.acut.symm.trans a0,q14,q15,p.cut15eight⟩
  simpa only [xx] using p.q13

#print axioms caps_low11_high13_fifteen_fourteen_incoming_profile
#print axioms caps_low11_high13_fifteen_fourteen_seventh_nine
#print axioms caps_low11_high13_fifteen_fourteen_eighth_profile
#print axioms caps_low11_high13_fifteen_fourteen_eighth_columns
end W20ScalarT240.Terminal13FifteenFourteenIncoming
