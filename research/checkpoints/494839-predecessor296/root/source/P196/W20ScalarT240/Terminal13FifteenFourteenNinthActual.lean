import P196.W20ScalarT240.Terminal13FifteenFourteenNinthAlgebra
import P196.W20ScalarT240.Terminal13FifteenFourteenWidthTen
import P196.W20ScalarT240.Terminal21SevenThreeNextActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal13FifteenFourteenNinth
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

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤52) (n : Nat) (hn0 : 0<n) (hn : n≤width)
    (r : Nat) (hr : r≤n-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) n ∧
      (rows.getD (base+(s+1)) []).take r=
        (step s ((rows.getD (base+s) []).take n) a.val).take r := by
  obtain ⟨a,cut,out⟩ :=
    caps_forward_prefix width rows hc base hb s hs n hn0 hn r hr
  refine ⟨a,cut,?_⟩
  simpa only [forwardPrefix,step] using out

private theorem next_lower (w a c e v h : Nat)
    (p : Terminal21SevenThreeNext.Selection w a c e v h) : 15≤w := by
  rcases p with p | p | p | p <;> omega

private theorem two_zero (a : Fin 2) (hne : a.val≠1) : a.val=0 := by
  have bound := a.isLt
  omega

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+16)-1=base+15 ∧ (base+15+1)%240=base+16 ∧
    (base+16+1)%240=base+17 ∧ base+15<240 ∧ base+16<240 ∧
    clock ((base+16)-1)=0 ∧ advance ((base+16)-1)≠1 ∧
    clock (base+16)=1 ∧ advance (base+16)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem sixteen_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (q16 : (rows.getD (base+16) []).take 9=[17,2,14,3,8,7,16,6,9])
    (cut16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1) :
    False := by
  obtain ⟨previous,next15,next16,lt15,lt16,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+15) lt15
  have edgeA : edgeB width ((base+16)-1) (rows.getD (base+15) [])
      (rows.getD (base+16) [])=true := by
    simpa only [previous,next15] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+16) lt16
  have edgeB' : edgeB width (base+16) (rows.getD (base+16) [])
      (rows.getD (base+17) [])=true := by
    simpa only [next16] using edgeB0
  have lo : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 9=0 := by
    change (norm ((rows.getD (base+16) []).take 9)
      (leftLow (base+16) (cut (base+16)))).2=0
    rw [q16]
    exact low_prefix_exit _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+16) _ _ edgeB'
  have value16 : (rows.getD (base+16) []).getD 8 0=9 :=
    take_value _ _ 9 8 (by decide) q16
  have previousB : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8=0 := by
    rw [highDigitAt_eq _ _ 8
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+16) []).getD 8 0+
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9)%10=0
    rw [value16,cut16]
  have nextCut : highCarryAt (rows.getD (base+17) [])
      (scalarCarry ((base+16+1)%240)) (9-1)=1 := by
    simpa only [next16] using cut17
  exact MovingColumnTrap.moving_no_trap width (base+16)
    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    9 (by decide) hw lo cut16 nextCut previousB

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k11 j : Fin 2) (w v : Fin 19) (a b c d A B C D : Fin 2) : Prop where
  earlier : ∃ X : Fin 19, ∃ I J : Fin 2,
    Terminal13FifteenFourteenIncoming.ActualProfile width rows base k11 X j I J
  later : ∃ W : Fin 19, ∃ E F G H I : Fin 2,
    Terminal21SevenThreeNext.ActualProfile rows base W E F G H I
  width_ten : 10≤width
  wval : w.val=(rows.getD (base+13) []).getD 8 0
  vval : v.val=(rows.getD (base+17) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9
  Acut : A.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8
  Bcut : B.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8
  Ccut : C.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8
  Dcut : D.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8
  q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,12,18,9,1+2*j.val,w.val]
  q14 : (rows.getD (base+14) []).take 9=early14 j w a
  q15 : (rows.getD (base+15) []).take 9=early15 j w a b
  q16 : (rows.getD (base+16) []).take 9=early16 j w a b c
  from16 : (rows.getD (base+17) []).take 8=early17 j w a b c d
  q17 : (rows.getD (base+17) []).take 8=[10,7,8,11,15,14,13,v.val]
  q18 : (rows.getD (base+18) []).take 8=late18 v A
  q19 : (rows.getD (base+19) []).take 8=late19 v A B
  q20 : (rows.getD (base+20) []).take 8=late20 v A B C
  q21 : (rows.getD (base+21) []).take 7=late21 v A B C D
  cut13eight : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0
  cut15eight : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=j.val
  cut17seven : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1
  cut19seven : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1
  cut20seven : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7=0
  gate13 : (w.val+a.val)/10=0
  gate15 : ((early15 j w a b).getD 8 0+c.val)/10=j.val
  gate17 : (v.val+A.val)/10=1
  gate19 : ((late19 v A B).getD 7 0+C.val)/10=1
  gate20 : ((late20 v A B C).getD 7 0+D.val)/10=0
  next_lower : 15≤(rows.getD (base+21) []).getD 6 0
  upper : v.val≤16
  sixteen_zero : v.val=16 → A.val=0
  late_selected : LateSelection v.val A.val C.val ((rows.getD (base+21) []).getD 6 0)
  source_selected : SourceCases j.val w.val a.val b.val c.val d.val v.val

theorem caps_low11_high13_fifteen_fourteen_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    ∃ j : Fin 2, ∃ w v : Fin 19, ∃ a b c d A B C D : Fin 2,
      ActualProfile width rows base k11 j w v a b c d A B C D := by
  obtain ⟨X,j,I,J,incoming⟩ :=
    Terminal13FifteenFourteenIncoming.caps_low11_high13_fifteen_fourteen_eighth_profile
      width rows hc base hb k11 hentry h13one hv hx
  obtain ⟨z,y,u,v0,A0,B0,C0,D0,E0,prior⟩ := incoming.prior
  obtain ⟨W,E,F,G,H,I25,later⟩ :=
    Terminal21SevenThreeNext.caps_low11_high13_fifteen_fourteen_next_profile
      width rows hc base hb k11 hentry h13one hv hx
  have hw10 := Terminal13FifteenFourteenIncoming.caps_low11_high13_fifteen_fourteen_width_ten
    width rows hc base hb k11 hentry h13one hv hx
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) hw10
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  obtain ⟨xlink,izero,_old14,_old15⟩ := incoming.selected
  have q13eight : (rows.getD (base+13) []).take 8=[8,6,6,8,12,18,9,1+2*j.val] := by
    simpa only [xlink] using incoming.q13
  have cut13eight : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=0 :=
    incoming.acut.symm.trans izero
  have cut15eight : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=j.val :=
    incoming.cut15eight
  have cut17seven : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 :=
    prior.acut.symm.trans prior.selected.2.1
  have cut19seven : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1 :=
    prior.ccut.symm.trans prior.selected.2.2.1
  have cut20seven : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7=0 :=
    prior.dcut.symm.trans prior.selected.2.2.2.1
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc _ (phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc _ (phase_lt base 15 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc _ (phase_lt base 17 hb (by decide)))
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc _ (phase_lt base 19 hb (by decide)))
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc _ (phase_lt base 20 hb (by decide)))
  let w0 := (rows.getD (base+13) []).getD 8 0
  have q13raw : (rows.getD (base+13) []).take 9=[8,6,6,8,12,18,9,1+2*j.val,w0] := by
    calc
      _ = (rows.getD (base+13) []).take 8 ++ [w0] :=
        take_succ_getD _ 8 (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw9)
      _ = [8,6,6,8,12,18,9,1+2*j.val,w0] :=
        congrArg (fun q : List Nat => q ++ [w0]) q13eight
  have wb : w0≤18 := ports13.2.2.1 w0
    (List.mem_of_mem_take (by rw [q13raw]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,12,18,9,1+2*j.val,w.val] := q13raw
  obtain ⟨a,acut,out13⟩ :=
    actual_forward width rows hc base hb 13 (by decide) 9 (by decide) hw9 9 (by decide)
  have q14 : (rows.getD (base+14) []).take 9=early14 j w a := by
    simpa only [q13,early14] using out13
  obtain ⟨b,bcut,out14⟩ :=
    actual_forward width rows hc base hb 14 (by decide) 9 (by decide) hw9 9 (by decide)
  have q15 : (rows.getD (base+15) []).take 9=early15 j w a b := by
    simpa only [q14,early15] using out14
  obtain ⟨c,ccut,out15⟩ :=
    actual_forward width rows hc base hb 15 (by decide) 9 (by decide) hw9 9 (by decide)
  have q16 : (rows.getD (base+16) []).take 9=early16 j w a b c := by
    simpa only [q15,early16] using out15
  obtain ⟨d,dcut,out16⟩ :=
    actual_forward width rows hc base hb 16 (by decide) 9 (by decide) hw9 8 (by decide)
  have from16 : (rows.getD (base+17) []).take 8=early17 j w a b c d := by
    simpa only [q16,early17] using out16
  have q17seven : (rows.getD (base+17) []).take 7=[10,7,8,11,15,14,13] := by
    simpa only [prior.selected.1] using prior.q17
  let v1 := (rows.getD (base+17) []).getD 7 0
  have q17raw : (rows.getD (base+17) []).take 8=[10,7,8,11,15,14,13,v1] := by
    calc
      _ = (rows.getD (base+17) []).take 7 ++ [v1] :=
        take_succ_getD _ 7 (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      _ = [10,7,8,11,15,14,13,v1] :=
        congrArg (fun q : List Nat => q ++ [v1]) q17seven
  have vb : v1≤18 := ports17.2.2.1 v1
    (List.mem_of_mem_take (by rw [q17raw]; simp))
  let v : Fin 19 := ⟨v1,Nat.lt_succ_of_le vb⟩
  have q17 : (rows.getD (base+17) []).take 8=[10,7,8,11,15,14,13,v.val] := q17raw
  have image17 : (early17 j w a b c d).getD 7 0=v.val :=
    (take_value (rows.getD (base+17) []) (early17 j w a b c d)
      8 7 (by decide) from16).symm
  have gate13 : (w.val+a.val)/10=0 :=
    carry_gate _ _ 8 0 a.val w.val
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw9)
      cut13eight acut.symm rfl
  have gate15 : ((early15 j w a b).getD 8 0+c.val)/10=j.val :=
    carry_gate _ _ 8 j.val c.val _
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw9)
      cut15eight ccut.symm (take_value _ _ 9 8 (by decide) q15)
  have early := early_certificate j w a b c d gate13 gate15
  rw [image17] at early
  obtain ⟨A,Acut,out17⟩ :=
    actual_forward width rows hc base hb 17 (by decide) 8 (by decide) hw8 8 (by decide)
  have q18 : (rows.getD (base+18) []).take 8=late18 v A := by
    simpa only [q17,late18] using out17
  obtain ⟨B,Bcut,out18⟩ :=
    actual_forward width rows hc base hb 18 (by decide) 8 (by decide) hw8 8 (by decide)
  have q19 : (rows.getD (base+19) []).take 8=late19 v A B := by
    simpa only [q18,late19] using out18
  obtain ⟨C,Ccut,out19⟩ :=
    actual_forward width rows hc base hb 19 (by decide) 8 (by decide) hw8 8 (by decide)
  have q20 : (rows.getD (base+20) []).take 8=late20 v A B C := by
    simpa only [q19,late20] using out19
  obtain ⟨D,Dcut,out20⟩ :=
    actual_forward width rows hc base hb 20 (by decide) 8 (by decide) hw8 7 (by decide)
  have q21 : (rows.getD (base+21) []).take 7=late21 v A B C D := by
    simpa only [q20,late21] using out20
  have gate17 : (v.val+A.val)/10=1 :=
    carry_gate _ _ 7 1 A.val v.val
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      cut17seven Acut.symm rfl
  have gate19 : ((late19 v A B).getD 7 0+C.val)/10=1 :=
    carry_gate _ _ 7 1 C.val _
      (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      cut19seven Ccut.symm (take_value _ _ 8 7 (by decide) q19)
  have gate20 : ((late20 v A B C).getD 7 0+D.val)/10=0 :=
    carry_gate _ _ 7 0 D.val _
      (by rw [ports20.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      cut20seven Dcut.symm (take_value _ _ 8 7 (by decide) q20)
  have lowerW := next_lower _ _ _ _ _ _ later.selected
  have lower : 15≤(rows.getD (base+21) []).getD 6 0 := by
    rw [←later.wval]
    exact lowerW
  have value21 : (rows.getD (base+21) []).getD 6 0=(late21 v A B C D).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q21
  have lateComputed := late_certificate v A B C D gate17 gate19 gate20
    (by rw [←value21]; exact lower)
  have late : LateCases v.val A.val C.val ((rows.getD (base+21) []).getD 6 0) := by
    rw [value21]
    exact lateComputed
  have sixteen_zero : v.val=16 → A.val=0 := by
    intro v16
    by_cases Aone : A.val=1
    · obtain ⟨_j0,_c0,d1,full16⟩ := early.2 v16
      exact False.elim (sixteen_trap width rows hc base hb hw9
        (q16.trans full16) (dcut.symm.trans d1) (Acut.symm.trans Aone))
    · exact two_zero A Aone
  have selected := late_refined _ _ _ _ late early.1 sixteen_zero
  have values := late_values _ _ _ _ selected
  have source_selected : SourceCases j.val w.val a.val b.val c.val d.val v.val := by
    have result := source_certificate j w a b c d gate13 gate15
      (by rw [image17]; exact values)
    simpa only [image17] using result
  refine ⟨j,w,v,a,b,c,d,A,B,C,D,?_⟩
  exact {
    earlier := ⟨X,I,J,incoming⟩
    later := ⟨W,E,F,G,H,I25,later⟩
    width_ten := hw10
    wval := rfl
    vval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    Acut := Acut
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    q13 := q13
    q14 := q14
    q15 := q15
    q16 := q16
    from16 := from16
    q17 := q17
    q18 := q18
    q19 := q19
    q20 := q20
    q21 := q21
    cut13eight := cut13eight
    cut15eight := cut15eight
    cut17seven := cut17seven
    cut19seven := cut19seven
    cut20seven := cut20seven
    gate13 := gate13
    gate15 := gate15
    gate17 := gate17
    gate19 := gate19
    gate20 := gate20
    next_lower := lower
    upper := early.1
    sixteen_zero := sixteen_zero
    late_selected := selected
    source_selected := source_selected }

theorem caps_low11_high13_fifteen_fourteen_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    (rows.getD (base+17) []).getD 7 0=11 ∨
    (rows.getD (base+17) []).getD 7 0=12 ∨
    (rows.getD (base+17) []).getD 7 0=16 := by
  obtain ⟨j,w,v,a,b,c,d,A,B,C,D,p⟩ :=
    caps_low11_high13_fifteen_fourteen_ninth_profile
      width rows hc base hb k11 hentry h13one hv hx
  have values := late_values _ _ _ _ p.late_selected
  simpa only [p.vval] using values

theorem caps_low11_high13_fifteen_fourteen_eighth_sixteen_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14)
    (h16 : (rows.getD (base+17) []).getD 7 0=16) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 := by
  obtain ⟨j,w,v,a,b,c,d,A,B,C,D,p⟩ :=
    caps_low11_high13_fifteen_fourteen_ninth_profile
      width rows hc base hb k11 hentry h13one hv hx
  exact p.Acut.symm.trans (p.sixteen_zero (p.vval.trans h16))

theorem caps_low11_high13_fifteen_fourteen_ninth_correlations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+17) []).getD 5 0=14) :
    SourceCases
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8)
      ((rows.getD (base+13) []).getD 8 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)
      (highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9)
      ((rows.getD (base+17) []).getD 7 0) := by
  obtain ⟨j,w,v,a,b,c,d,A,B,C,D,p⟩ :=
    caps_low11_high13_fifteen_fourteen_ninth_profile
      width rows hc base hb k11 hentry h13one hv hx
  have selected := p.source_selected
  rw [p.wval,p.acut,p.bcut,p.ccut,p.dcut,p.vval] at selected
  rw [←p.cut15eight] at selected
  exact selected

#print axioms caps_low11_high13_fifteen_fourteen_ninth_profile
#print axioms caps_low11_high13_fifteen_fourteen_eighth_values
#print axioms caps_low11_high13_fifteen_fourteen_eighth_sixteen_cut_zero
#print axioms caps_low11_high13_fifteen_fourteen_ninth_correlations
end W20ScalarT240.Terminal13FifteenFourteenNinth
