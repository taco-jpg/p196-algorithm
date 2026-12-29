import P196.W20ScalarT240.Terminal13SevenTenThirteenFourteenNinthAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosedActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal13SevenTenThirteenFourteenNinth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

structure SourceProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+13) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10
  q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,11+2*i.val,z.val]
  q14 : (rows.getD (base+14) []).take 10=source14 i.val z.val a.val
  q15 : (rows.getD (base+15) []).take 10=source15 i.val z.val a.val b.val
  q16 : (rows.getD (base+16) []).take 10=source16 i.val z.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 9=source17 i.val z.val a.val b.val c.val d.val
  old13cut9 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1
  old15cut9 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=i.val
  gate13 : (z.val+a.val)/10=1
  gate15 : ((source15 i.val z.val a.val b.val).getD 9 0+c.val)/10=i.val
  lower17 : 5≤(rows.getD (base+17) []).getD 8 0

theorem caps_phase13_eleven_thirteen_ninth_lower_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width) (i : Fin 2)
    (entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,11+2*i.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=i.val) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, SourceProfile rows base i z a b c d := by
  have p13:=edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let z0 := (rows.getD (base+13) []).getD 9 0
  have q13raw : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,11+2*i.val,z0] :=
    (take_succ_getD _ 9 (by rw [p13.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry13)
  have zb : z0≤18 := p13.2.2.1 z0 (List.mem_of_mem_take (by rw [q13raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,11+2*i.val,z.val] := q13raw
  obtain ⟨a,ad,e13⟩:=caps_forward_prefix width rows hc base hb
    13 (by decide) 10 (by decide) hw 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 := ad
  have q14 : (rows.getD (base+14) []).take 10=source14 i.val z.val a.val := by
    change (rows.getD (base+14) []).take 10=
      (step 13 ((rows.getD (base+13) []).take 10) a.val).take 10 at e13
    simpa only [q13,source14] using e13
  obtain ⟨b,bd,e14⟩:=caps_forward_prefix width rows hc base hb
    14 (by decide) 10 (by decide) hw 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 := bd
  have q15 : (rows.getD (base+15) []).take 10=source15 i.val z.val a.val b.val := by
    change (rows.getD (base+15) []).take 10=
      (step 14 ((rows.getD (base+14) []).take 10) b.val).take 10 at e14
    simpa only [q14,source15] using e14
  obtain ⟨c,cd,e15⟩:=caps_forward_prefix width rows hc base hb
    15 (by decide) 10 (by decide) hw 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 := cd
  have q16 : (rows.getD (base+16) []).take 10=source16 i.val z.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 10=
      (step 15 ((rows.getD (base+15) []).take 10) c.val).take 10 at e15
    simpa only [q15,source16] using e15
  obtain ⟨d,dd,e16⟩:=caps_forward_prefix width rows hc base hb
    16 (by decide) 10 (by decide) hw 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := dd
  have q17 : (rows.getD (base+17) []).take 9=source17 i.val z.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 9=
      (step 16 ((rows.getD (base+16) []).take 10) d.val).take 9 at e16
    simpa only [q16,source17] using e16
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=
      (z.val+highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10)/10 := by
    simpa only [zval] using highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13)) 9 (by rw [p13.1]; omega)
  have gate13 : (z.val+a.val)/10=1 := by
    rw [←acut] at rec13
    exact rec13.symm.trans cut13
  have p15:=edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have rec15:=highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15)) 9
    (by rw [p15.1]; omega)
  have gate15 : ((source15 i.val z.val a.val b.val).getD 9 0+c.val)/10=i.val := by
    rw [take_value _ _ 10 9 (by decide) q15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have lower17 : 5≤(rows.getD (base+17) []).getD 8 0 := by
    rw [take_value _ _ 9 8 (by decide) q17]
    exact source_lower i z a b c d gate13 gate15
  exact ⟨z,a,b,c,d,{
    zval:=zval,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut
    q13:=q13,q14:=q14,q15:=q15,q16:=q16,q17:=q17
    old13cut9:=cut13,old15cut9:=cut15,gate13:=gate13,gate15:=gate15,lower17:=lower17 }⟩

structure EarlyProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 10) (a b c d e : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+17) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,14,z.val]
  q18 : (rows.getD (base+18) []).take 9=early18 z.val a.val
  q19 : (rows.getD (base+19) []).take 9=early19 z.val a.val b.val
  q20 : (rows.getD (base+20) []).take 9=early20 z.val a.val b.val c.val
  q21 : (rows.getD (base+21) []).take 8=early21 z.val a.val b.val c.val d.val
  gate17 : (z.val+a.val)/10=0
  gate18 : ((early18 z.val a.val).getD 8 0+b.val)/10=0
  gate19 : ((early19 z.val a.val b.val).getD 8 0+c.val)/10=1
  gate21 : ((early21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=0
  lower21 : 4≤(rows.getD (base+21) []).getD 7 0
  select : Allowed21 ((rows.getD (base+21) []).getD 7 0) e.val →
    NinthCases z.val a.val b.val c.val d.val ((rows.getD (base+21) []).getD 7 0)

theorem caps_phase17_fourteen_ninth_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,14])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0)
    (cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0) :
    ∃ z : Fin 10, ∃ a b c d e : Fin 2, EarlyProfile rows base z a b c d e := by
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let z0 := (rows.getD (base+17) []).getD 8 0
  have q17raw : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,14,z0] :=
    (take_succ_getD _ 8 (by rw [p17.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry17)
  have zb : z0<10 := by
    have rr:=highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 8
      (by rw [p17.1]; omega)
    change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=
      (z0+highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9)/10 at rr
    rw [cut17] at rr
    omega
  let z : Fin 10 := ⟨z0,zb⟩
  have zval : z.val=(rows.getD (base+17) []).getD 8 0 := rfl
  have q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,14,z.val] := q17raw
  obtain ⟨a,ad,e17⟩:=caps_forward_prefix width rows hc base hb
    17 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := ad
  have q18 : (rows.getD (base+18) []).take 9=early18 z.val a.val := by
    change (rows.getD (base+18) []).take 9=
      (step 17 ((rows.getD (base+17) []).take 9) a.val).take 9 at e17
    simpa only [q17,early18] using e17
  obtain ⟨b,bd,e18⟩:=caps_forward_prefix width rows hc base hb
    18 (by decide) 9 (by decide) hw 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9 := bd
  have q19 : (rows.getD (base+19) []).take 9=early19 z.val a.val b.val := by
    change (rows.getD (base+19) []).take 9=
      (step 18 ((rows.getD (base+18) []).take 9) b.val).take 9 at e18
    simpa only [q18,early19] using e18
  obtain ⟨c,cd,e19⟩:=caps_forward_prefix width rows hc base hb
    19 (by decide) 9 (by decide) hw 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9 := cd
  have q20 : (rows.getD (base+20) []).take 9=early20 z.val a.val b.val c.val := by
    change (rows.getD (base+20) []).take 9=
      (step 19 ((rows.getD (base+19) []).take 9) c.val).take 9 at e19
    simpa only [q19,early20] using e19
  obtain ⟨d,dd,e20⟩:=caps_forward_prefix width rows hc base hb
    20 (by decide) 9 (by decide) hw 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9 := dd
  have q21 : (rows.getD (base+21) []).take 8=early21 z.val a.val b.val c.val d.val := by
    change (rows.getD (base+21) []).take 8=
      (step 20 ((rows.getD (base+20) []).take 9) d.val).take 8 at e20
    simpa only [q20,early21] using e20
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let e0 := highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  have eb : e0≤1:=highCarryAt_le_one _ _ 8 p21.2.2.1 (scalarCarry_le_one _)
  let e : Fin 2 := ⟨e0,Nat.lt_succ_of_le eb⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8:=rfl
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=
      (z.val+highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9)/10 := by
    simpa only [zval] using highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 8 (by rw [p17.1]; omega)
  have gate17 : (z.val+a.val)/10=0 := by
    rw [←acut] at rec17
    exact rec17.symm.trans cut17
  have p18:=edge_ports width (base+18) _ _
    (actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide)))
  have rec18:=highCarryAt_eq (rows.getD (base+18) []) (scalarCarry (base+18)) 8
    (by rw [p18.1]; omega)
  have gate18 : ((early18 z.val a.val).getD 8 0+b.val)/10=0 := by
    rw [take_value _ _ 9 8 (by decide) q18,←bcut] at rec18
    exact rec18.symm.trans cut18
  have p19:=edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have rec19:=highCarryAt_eq (rows.getD (base+19) []) (scalarCarry (base+19)) 8
    (by rw [p19.1]; omega)
  have gate19 : ((early19 z.val a.val b.val).getD 8 0+c.val)/10=1 := by
    rw [take_value _ _ 9 8 (by decide) q19,←ccut] at rec19
    exact rec19.symm.trans cut19
  have rec21:=highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 7
    (by rw [p21.1]; omega)
  have gate21 : ((early21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=0 := by
    rw [take_value _ _ 8 7 (by decide) q21,←ecut] at rec21
    exact rec21.symm.trans cut21
  have checked:=early_certificate z a b c d e gate17 gate18 gate19 gate21
  have value21:=take_value _ _ 8 7 (by decide) q21
  have lower21 : 4≤(rows.getD (base+21) []).getD 7 0 := by
    rw [value21]
    exact checked.1
  have select : Allowed21 ((rows.getD (base+21) []).getD 7 0) e.val →
      NinthCases z.val a.val b.val c.val d.val ((rows.getD (base+21) []).getD 7 0) := by
    rw [value21]
    exact checked.2
  exact ⟨z,a,b,c,d,e,{
    zval:=zval,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut,ecut:=ecut
    q17:=q17,q18:=q18,q19:=q19,q20:=q20,q21:=q21
    gate17:=gate17,gate18:=gate18,gate19:=gate19,gate21:=gate21,lower21:=lower21,select:=select }⟩

structure LateProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (a b c : Fin 2) : Prop where
  tval : t.val=(rows.getD (base+21) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,t.val]
  q22 : (rows.getD (base+22) []).take 8=late22 t.val a.val
  q23 : (rows.getD (base+23) []).take 8=late23 t.val a.val b.val
  gate21 : (t.val+a.val)/10=0
  gate23 : ((late23 t.val a.val b.val).getD 7 0+c.val)/10=0
  lower : 4≤t.val
  selected : LateCases t.val a.val c.val

theorem caps_phase21_seven_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (entry21 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,7])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0)
    (lower : 4≤(rows.getD (base+21) []).getD 7 0) :
    ∃ t : Fin 19, ∃ a b c : Fin 2, LateProfile rows base t a b c := by
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let t0 := (rows.getD (base+21) []).getD 7 0
  have q21raw : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,t0] :=
    (take_succ_getD _ 7 (by rw [p21.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [t0]) entry21)
  have tb : t0≤18:=p21.2.2.1 t0 (List.mem_of_mem_take (by rw [q21raw]; simp))
  let t : Fin 19:=⟨t0,Nat.lt_succ_of_le tb⟩
  have tval : t.val=(rows.getD (base+21) []).getD 7 0:=rfl
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,t.val]:=q21raw
  obtain ⟨a,ad,e21⟩:=caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8:=ad
  have q22 : (rows.getD (base+22) []).take 8=late22 t.val a.val := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) a.val).take 8 at e21
    simpa only [q21,late22] using e21
  obtain ⟨b,bd,e22⟩:=caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) hw 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8:=bd
  have q23 : (rows.getD (base+23) []).take 8=late23 t.val a.val b.val := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) b.val).take 8 at e22
    simpa only [q22,late23] using e22
  have p23:=edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  let c0:=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  have cb : c0≤1:=highCarryAt_le_one _ _ 8 p23.2.2.1 (scalarCarry_le_one _)
  let c : Fin 2:=⟨c0,Nat.lt_succ_of_le cb⟩
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8:=rfl
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=
      (t.val+highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8)/10 := by
    simpa only [tval] using highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 7 (by rw [p21.1]; omega)
  have gate21 : (t.val+a.val)/10=0 := by
    rw [←acut] at rec21
    exact rec21.symm.trans cut21
  have rec23:=highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 7
    (by rw [p23.1]; omega)
  have gate23 : ((late23 t.val a.val b.val).getD 7 0+c.val)/10=0 := by
    rw [take_value _ _ 8 7 (by decide) q23,←ccut] at rec23
    exact rec23.symm.trans cut23
  have tlower : 4≤t.val:=lower
  exact ⟨t,a,b,c,{
    tval:=tval,acut:=acut,bcut:=bcut,ccut:=ccut
    q21:=q21,q22:=q22,q23:=q23,gate21:=gate21,gate23:=gate23,lower:=tlower
    selected:=late_certificate t a b c tlower gate21 gate23 }⟩

theorem caps_phase20_ninth_high_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (eighth19 : (rows.getD (base+19) []).getD 7 0=6)
    (ninth19 : (rows.getD (base+19) []).getD 8 0=9)
    (eighth20 : (rows.getD (base+20) []).getD 7 0=14)
    (ninth20 : (rows.getD (base+20) []).getD 8 0=9)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=1)
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1) : False := by
  have p19:=edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have p20:=edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have bound19 : lowCarryAt (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 7≤1 :=
    lowCarryAt_le_one _ _ 7 p19.2.2.1 (leftLow_le_one _ _)
  have low19eight : lowCarryAt (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 8=0 := by
    have rec:=lowCarryAt_succ (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 7 (by rw [p19.1]; omega)
    rw [eighth19] at rec
    omega
  have low19nine : lowCarryAt (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 9=0 := by
    have rec:=lowCarryAt_succ (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 8 (by rw [p19.1]; omega)
    rw [ninth19,low19eight] at rec
    exact rec
  have bound20 : lowCarryAt (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 7≤1 :=
    lowCarryAt_le_one _ _ 7 p20.2.2.1 (leftLow_le_one _ _)
  have low20eight : lowCarryAt (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 8=1 := by
    have rec:=lowCarryAt_succ (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 7 (by rw [p20.1]; omega)
    rw [eighth20] at rec
    omega
  have low20nine : lowCarryAt (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 9=1 := by
    have rec:=lowCarryAt_succ (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 8 (by rw [p20.1]; omega)
    rw [ninth20,low20eight] at rec
    exact rec
  have previous : highDigitAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8=0 := by
    rw [highDigitAt_eq _ _ 8 (by rw [p20.1]; omega),ninth20,cut20]
  have pred : (base+20)-1=base+19 := by omega
  have next19 : (base+19+1)%240=base+20 := by have bound:=phase_lt base 20 hb (by decide); omega
  have next20 : (base+20+1)%240=base+21 := by have bound:=phase_lt base 21 hb (by decide); omega
  have edge19 : edgeB width ((base+20)-1) (rows.getD (base+19) []) (rows.getD (base+20) [])=true := by
    rw [pred]
    simpa only [next19] using actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide))
  have edge20 : edgeB width (base+20) (rows.getD (base+20) []) (rows.getD (base+21) [])=true := by
    simpa only [next20] using actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide))
  have clock19 : clock ((base+20)-1)=0 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance19 : advance ((base+20)-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock20 : clock (base+20)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance20 : advance (base+20)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have source_low : lowCarryAt (rows.getD (base+19) []) (leftLow ((base+20)-1) (cut ((base+20)-1))) 9=0 := by
    simpa only [pred] using low19nine
  have source_high : highCarryAt (rows.getD (base+19) []) (scalarCarry ((base+20)-1)) 9=1 := by
    simpa only [pred] using cut19
  have target : highCarryAt (rows.getD (base+21) []) (scalarCarry ((base+20+1)%240)) (9-1)=1 := by
    simpa only [next20] using cut21
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edge19 edge20 clock19 advance19 clock20 advance20
    9 (by decide) hw source_low source_high low20nine cut20 target previous

structure JointProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal13SevenTenThirteenFifteenLateClosed.RefinedProfile rows base
  source : ∃ i : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2, SourceProfile rows base i z a b c d
  early : ∃ z : Fin 10, ∃ a b c d e : Fin 2, EarlyProfile rows base z a b c d e
  late : ∃ t : Fin 19, ∃ a b c : Fin 2, LateProfile rows base t a b c
  ninth17 : (rows.getD (base+17) []).getD 8 0=9
  cut17nine : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=0
  cut18nine : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9=0
  cut19nine : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=1
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,14,9]
  eighth19 : (rows.getD (base+19) []).getD 7 0=6
  ninth19 : (rows.getD (base+19) []).getD 8 0=9
  eighth20 : (rows.getD (base+20) []).getD 7 0=14
  ninth20 : (rows.getD (base+20) []).getD 8 0=9
  eighth21 : (rows.getD (base+21) []).getD 7 0=
    4+highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9
  complement : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9+
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1
  selected : (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=0 ∧
      (rows.getD (base+21) []).getD 7 0=4 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1) ∨
    (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1 ∧
      (rows.getD (base+21) []).getD 7 0=5 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0)

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFifteenLateClosed.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    JointProfile rows base

theorem caps_low11_phase13_seven_ten_thirteen_fourteen_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenFifteenLateClosed.caps_low11_phase13_seven_ten_thirteen_fifteen_late_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  have high:=prior.nine_high fifth25 cut25
  have hw10:=(Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25).1
  have entry13:=(Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_rows
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).1
  have source : ∃ i : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      SourceProfile rows base i z a b c d := by
    rcases high.source13 with h | h
    · have fixed13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,11] := by
        simpa only [h.1] using entry13
      obtain ⟨z,a,b,c,d,profile⟩:=caps_phase13_eleven_thirteen_ninth_lower_profile
        width rows hc base hb hw10 0 fixed13 high.cut13_nine h.2
      exact ⟨0,z,a,b,c,d,profile⟩
    · have fixed13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,13] := by
        simpa only [h.1] using entry13
      obtain ⟨z,a,b,c,d,profile⟩:=caps_phase13_eleven_thirteen_ninth_lower_profile
        width rows hc base hb hw10 1 fixed13 high.cut13_nine h.2
      exact ⟨1,z,a,b,c,d,profile⟩
  obtain ⟨i,z13,a13,b14,c15,d16,sourceP⟩:=source
  obtain ⟨z,a,b,c,d,e,earlyP⟩:=caps_phase17_fourteen_ninth_forward
    width rows hc base hb (Nat.le_trans (by decide) hw10)
    high.q17 high.cut17_eight high.cut18_eight high.cut19_eight high.cut21_seven
  obtain ⟨oldY,oldA,oldB,oldC,oldD,oldE,oldEarly,t0,e0,f0,g0,h0,oldLate,
      x0,a0,b0,c0,d0,oldForward,oldSelected⟩:=high.early.joint
  have t07 : t0.val=7:=oldForward.tval.trans high.seventh21
  have g00 : g0.val=0 := by
    rcases oldLate.selected with h | h | h | h <;> omega
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0 :=
    oldLate.ccut.symm.trans g00
  obtain ⟨t,A,B,C,lateP⟩:=caps_phase21_seven_eighth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw10)
    high.q21 high.cut21_seven cut23 earlyP.lower21
  have allowed : Allowed21 ((rows.getD (base+21) []).getD 7 0) e.val := by
    simpa only [lateP.tval,lateP.acut,earlyP.ecut] using
      late_allowed t.val A.val C.val lateP.selected
  have lowerz : 5≤z.val := by simpa only [earlyP.zval] using sourceP.lower17
  have forced:=ninth_lower_select z.val a.val b.val c.val d.val
    ((rows.getD (base+21) []).getD 7 0) lowerz (earlyP.select allowed)
  have z9:=forced.1
  have a_zero:=forced.2.1
  have b_zero:=forced.2.2.1
  have c_one:=forced.2.2.2.1
  have target_value:=forced.2.2.2.2
  have q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,14,9] := by
    simpa only [z9] using earlyP.q17
  have eighth19 : (rows.getD (base+19) []).getD 7 0=6 :=
    (take_value _ _ 9 7 (by decide) earlyP.q19).trans
      (by simpa only [z9,a_zero,b_zero] using ninth_nine_rows.1)
  have ninth19 : (rows.getD (base+19) []).getD 8 0=9 :=
    (take_value _ _ 9 8 (by decide) earlyP.q19).trans
      (by simpa only [z9,a_zero,b_zero] using ninth_nine_rows.2.1)
  have eighth20 : (rows.getD (base+20) []).getD 7 0=14 :=
    (take_value _ _ 9 7 (by decide) earlyP.q20).trans
      (by simpa only [z9,a_zero,b_zero,c_one] using ninth_nine_rows.2.2.1)
  have ninth20 : (rows.getD (base+20) []).getD 8 0=9 :=
    (take_value _ _ 9 8 (by decide) earlyP.q20).trans
      (by simpa only [z9,a_zero,b_zero,c_one] using ninth_nine_rows.2.2.2)
  have source_high : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=1 :=
    earlyP.ccut.symm.trans c_one
  have db:=d.isLt
  have eb:=e.isLt
  have dcases : d.val=0 ∨ d.val=1 := by omega
  have complement : d.val+e.val=1 := by
    rcases dcases with hd | hd
    · rcases allowed with h | h | h <;> omega
    · by_cases he : e.val=0
      · omega
      · have e_one : e.val=1 := by omega
        exact False.elim (caps_phase20_ninth_high_dead_excluded width rows hc base hb
          (Nat.le_trans (by decide) hw10) eighth19 ninth19 eighth20 ninth20
          source_high (earlyP.dcut.symm.trans hd) (earlyP.ecut.symm.trans e_one))
  have selected :
      (d.val=0 ∧ (rows.getD (base+21) []).getD 7 0=4 ∧ e.val=1) ∨
      (d.val=1 ∧ (rows.getD (base+21) []).getD 7 0=5 ∧ e.val=0) := by
    rcases dcases with hd | hd
    · exact Or.inl ⟨hd,by omega,by omega⟩
    · exact Or.inr ⟨hd,by omega,by omega⟩
  have physical_selected :
      (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=0 ∧
        (rows.getD (base+21) []).getD 7 0=4 ∧
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1) ∨
      (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1 ∧
        (rows.getD (base+21) []).getD 7 0=5 ∧
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0) := by
    simpa only [earlyP.dcut,earlyP.ecut] using selected
  exact {
    prior:=high
    source:=⟨i,z13,a13,b14,c15,d16,sourceP⟩
    early:=⟨z,a,b,c,d,e,earlyP⟩,late:=⟨t,A,B,C,lateP⟩
    ninth17:=earlyP.zval.symm.trans z9
    cut17nine:=earlyP.acut.symm.trans a_zero
    cut18nine:=earlyP.bcut.symm.trans b_zero,cut19nine:=source_high
    q17:=q17,eighth19:=eighth19,ninth19:=ninth19,eighth20:=eighth20,ninth20:=ninth20
    eighth21:=by simpa only [earlyP.dcut] using target_value
    complement:=by simpa only [earlyP.dcut,earlyP.ecut] using complement
    selected:=physical_selected }

theorem caps_low11_phase13_seven_ten_thirteen_fourteen_ninth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1) :
    (rows.getD (base+17) []).getD 8 0=9 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=0 ∧
    highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9=0 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=1 ∧
    (rows.getD (base+21) []).getD 7 0=
      4+highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9 ∧
    highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9+
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1 ∧
    ((rows.getD (base+21) []).getD 7 0=4 ∨ (rows.getD (base+21) []).getD 7 0=5) := by
  have p:=(caps_low11_phase13_seven_ten_thirteen_fourteen_ninth_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).nine_high fifth25 cut25
  refine ⟨p.ninth17,p.cut17nine,p.cut18nine,p.cut19nine,p.eighth21,p.complement,?_⟩
  rcases p.selected with h | h
  · exact Or.inl h.2.1
  · exact Or.inr h.2.1

#print axioms caps_phase13_eleven_thirteen_ninth_lower_profile
#print axioms caps_phase17_fourteen_ninth_forward
#print axioms caps_phase21_seven_eighth_profile
#print axioms caps_phase20_ninth_high_dead_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_fourteen_ninth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_fourteen_ninth_ports
end W20ScalarT240.Terminal13SevenTenThirteenFourteenNinth
