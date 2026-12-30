import P196.W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturnActual

namespace W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosed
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

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr


structure LateProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d e D : Fin 2) : Prop where
  yval : y.val=(rows.getD (base+21) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8
  Dcut : D.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8
  q21 : (rows.getD (base+21) []).take 9=[9,5,13,7,8,6,7,4,y.val]
  q22 : (rows.getD (base+22) []).take 9=late22 y.val a.val
  q23 : (rows.getD (base+23) []).take 9=late23 y.val a.val b.val
  q24 : (rows.getD (base+24) []).take 9=late24 y.val a.val b.val c.val
  q25 : (rows.getD (base+25) []).take 8=late25 y.val a.val b.val c.val d.val
  gate21 : (y.val+a.val)/10=1
  gate22 : ((late22 y.val a.val).getD 8 0+b.val)/10=1
  gate23 : ((late23 y.val a.val b.val).getD 8 0+c.val)/10=0
  gate24 : ((late24 y.val a.val b.val c.val).getD 8 0+d.val)/10=D.val
  gate25 : ((late25 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1
  selected : LateCases y.val a.val c.val D.val
    ((rows.getD (base+25) []).getD 7 0) e.val

theorem caps_phase21_four_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,4])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1)
    (cut22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8=1)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8=0)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1) :
    ∃ y : Fin 19, ∃ a b c d e D : Fin 2, LateProfile rows base y a b c d e D := by
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let y0:=(rows.getD (base+21) []).getD 8 0
  have q21raw : (rows.getD (base+21) []).take 9=[9,5,13,7,8,6,7,4,y0] := by
    calc
      _ = (rows.getD (base+21) []).take 8 ++ [y0] :=
        take_succ_getD _ 8 (by rw [p21.1]; omega)
      _ = [9,5,13,7,8,6,7,4] ++ [y0] := by rw [entry21]
      _ = _ := rfl
  have yb : y0≤18 := p21.2.2.1 y0 (List.mem_of_mem_take (by rw [q21raw]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have yval : y.val=(rows.getD (base+21) []).getD 8 0 := rfl
  have q21 : (rows.getD (base+21) []).take 9=[9,5,13,7,8,6,7,4,y.val] := q21raw
  obtain ⟨a,ad,e21⟩:=caps_forward_prefix width rows hc base hb
    21 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9 := ad
  have q22 : (rows.getD (base+22) []).take 9=late22 y.val a.val := by
    change (rows.getD (base+22) []).take 9=
      (step 21 ((rows.getD (base+21) []).take 9) a.val).take 9 at e21
    simpa only [q21,late22] using e21
  obtain ⟨b,bd,e22⟩:=caps_forward_prefix width rows hc base hb
    22 (by decide) 9 (by decide) hw 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9 := bd
  have q23 : (rows.getD (base+23) []).take 9=late23 y.val a.val b.val := by
    change (rows.getD (base+23) []).take 9=
      (step 22 ((rows.getD (base+22) []).take 9) b.val).take 9 at e22
    simpa only [q22,late23] using e22
  obtain ⟨c,cd,e23⟩:=caps_forward_prefix width rows hc base hb
    23 (by decide) 9 (by decide) hw 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9 := cd
  have q24 : (rows.getD (base+24) []).take 9=late24 y.val a.val b.val c.val := by
    change (rows.getD (base+24) []).take 9=
      (step 23 ((rows.getD (base+23) []).take 9) c.val).take 9 at e23
    simpa only [q23,late24] using e23
  obtain ⟨d,dd,e24⟩:=caps_forward_prefix width rows hc base hb
    24 (by decide) 9 (by decide) hw 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9 := dd
  have q25 : (rows.getD (base+25) []).take 8=late25 y.val a.val b.val c.val d.val := by
    change (rows.getD (base+25) []).take 8=
      (step 24 ((rows.getD (base+24) []).take 9) d.val).take 8 at e24
    simpa only [q24,late25] using e24
  have p22:=edge_ports width (base+22) _ _
    (actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide)))
  have p23:=edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have p24:=edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide)))
  have p25:=edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8,
    Nat.lt_succ_of_le (p25.2.2.2.2.1 8)⟩
  let D : Fin 2 := ⟨highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8,
    Nat.lt_succ_of_le (p24.2.2.2.2.1 8)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8 := rfl
  have Dcut : D.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8 := rfl
  have rec21:=highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 8
    (by rw [p21.1]; omega)
  have gate21 : (y.val+a.val)/10=1 := by
    rw [←yval,←acut] at rec21
    exact rec21.symm.trans cut21
  have rec22:=highCarryAt_eq (rows.getD (base+22) []) (scalarCarry (base+22)) 8
    (by rw [p22.1]; omega)
  have gate22 : ((late22 y.val a.val).getD 8 0+b.val)/10=1 := by
    rw [take_value _ _ 9 8 (by decide) q22,←bcut] at rec22
    exact rec22.symm.trans cut22
  have rec23:=highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 8
    (by rw [p23.1]; omega)
  have gate23 : ((late23 y.val a.val b.val).getD 8 0+c.val)/10=0 := by
    rw [take_value _ _ 9 8 (by decide) q23,←ccut] at rec23
    exact rec23.symm.trans cut23
  have rec24:=highCarryAt_eq (rows.getD (base+24) []) (scalarCarry (base+24)) 8
    (by rw [p24.1]; omega)
  have gate24 : ((late24 y.val a.val b.val c.val).getD 8 0+d.val)/10=D.val := by
    rw [take_value _ _ 9 8 (by decide) q24,←dcut] at rec24
    exact rec24.symm.trans Dcut.symm
  have rec25:=highCarryAt_eq (rows.getD (base+25) []) (scalarCarry (base+25)) 7
    (by rw [p25.1]; omega)
  have gate25 : ((late25 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1 := by
    rw [take_value _ _ 8 7 (by decide) q25,←ecut] at rec25
    exact rec25.symm.trans cut25
  have selected : LateCases y.val a.val c.val D.val
      ((rows.getD (base+25) []).getD 7 0) e.val := by
    rw [take_value _ _ 8 7 (by decide) q25]
    exact late_certificate y a b c d e D gate21 gate22 gate23 gate24 gate25
  exact ⟨y,a,b,c,d,e,D,{
    yval:=yval,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut
    ecut:=ecut,Dcut:=Dcut,q21:=q21,q22:=q22,q23:=q23,q24:=q24,q25:=q25
    gate21:=gate21,gate22:=gate22,gate23:=gate23,gate24:=gate24,gate25:=gate25
    selected:=selected }⟩

structure EarlyProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFourteenNinth.JointProfile rows base
  xval : x.val=(rows.getD (base+17) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10
  old20cut9 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=0
  q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,11,13,17,14,9,x.val]
  q18 : (rows.getD (base+18) []).take 10=early18 x.val a.val
  q19 : (rows.getD (base+19) []).take 10=early19 x.val a.val b.val
  q20 : (rows.getD (base+20) []).take 10=early20 x.val a.val b.val c.val
  q21 : (rows.getD (base+21) []).take 9=early21 x.val a.val b.val c.val d.val
  gate17 : (x.val+a.val)/10=0
  gate18 : ((early18 x.val a.val).getD 9 0+b.val)/10=0
  gate19 : ((early19 x.val a.val b.val).getD 9 0+c.val)/10=1
  gate20 : ((early20 x.val a.val b.val c.val).getD 9 0+d.val)/10=0
  tenth_one : x.val=1
  cut19zero : c.val=0

theorem caps_phase17_four_target_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (prior : Terminal13SevenTenThirteenFourteenNinth.JointProfile rows base)
    (four : (rows.getD (base+21) []).getD 7 0=4)
    (target : (rows.getD (base+21) []).getD 8 0=16 ∨
      (rows.getD (base+21) []).getD 8 0=18) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, EarlyProfile rows base x a b c d := by
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let x0:=(rows.getD (base+17) []).getD 9 0
  have q17raw : (rows.getD (base+17) []).take 10=[10,7,6,8,11,13,17,14,9,x0] := by
    calc
      _ = (rows.getD (base+17) []).take 9 ++ [x0] :=
        take_succ_getD _ 9 (by rw [p17.1]; omega)
      _ = [10,7,6,8,11,13,17,14,9] ++ [x0] := by rw [prior.q17]
      _ = _ := rfl
  have xb : x0≤18 := p17.2.2.1 x0 (List.mem_of_mem_take (by rw [q17raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+17) []).getD 9 0 := rfl
  have q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,11,13,17,14,9,x.val] := q17raw
  have cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=0 := by
    have image:=prior.eighth21
    omega
  obtain ⟨a,ad,e17⟩:=caps_forward_prefix width rows hc base hb
    17 (by decide) 10 (by decide) hw 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10 := ad
  have q18 : (rows.getD (base+18) []).take 10=early18 x.val a.val := by
    change (rows.getD (base+18) []).take 10=
      (step 17 ((rows.getD (base+17) []).take 10) a.val).take 10 at e17
    simpa only [q17,early18] using e17
  obtain ⟨b,bd,e18⟩:=caps_forward_prefix width rows hc base hb
    18 (by decide) 10 (by decide) hw 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10 := bd
  have q19 : (rows.getD (base+19) []).take 10=early19 x.val a.val b.val := by
    change (rows.getD (base+19) []).take 10=
      (step 18 ((rows.getD (base+18) []).take 10) b.val).take 10 at e18
    simpa only [q18,early19] using e18
  obtain ⟨c,cd,e19⟩:=caps_forward_prefix width rows hc base hb
    19 (by decide) 10 (by decide) hw 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10 := cd
  have q20 : (rows.getD (base+20) []).take 10=early20 x.val a.val b.val c.val := by
    change (rows.getD (base+20) []).take 10=
      (step 19 ((rows.getD (base+19) []).take 10) c.val).take 10 at e19
    simpa only [q19,early20] using e19
  obtain ⟨d,dd,e20⟩:=caps_forward_prefix width rows hc base hb
    20 (by decide) 10 (by decide) hw 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10 := dd
  have q21 : (rows.getD (base+21) []).take 9=early21 x.val a.val b.val c.val d.val := by
    change (rows.getD (base+21) []).take 9=
      (step 20 ((rows.getD (base+20) []).take 10) d.val).take 9 at e20
    simpa only [q20,early21] using e20
  have rec17:=highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 9
    (by rw [p17.1]; omega)
  have gate17 : (x.val+a.val)/10=0 := by
    rw [←xval,←acut] at rec17
    exact rec17.symm.trans prior.cut17nine
  have p18:=edge_ports width (base+18) _ _
    (actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide)))
  have rec18:=highCarryAt_eq (rows.getD (base+18) []) (scalarCarry (base+18)) 9
    (by rw [p18.1]; omega)
  have gate18 : ((early18 x.val a.val).getD 9 0+b.val)/10=0 := by
    rw [take_value _ _ 10 9 (by decide) q18,←bcut] at rec18
    exact rec18.symm.trans prior.cut18nine
  have p19:=edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have rec19:=highCarryAt_eq (rows.getD (base+19) []) (scalarCarry (base+19)) 9
    (by rw [p19.1]; omega)
  have gate19 : ((early19 x.val a.val b.val).getD 9 0+c.val)/10=1 := by
    rw [take_value _ _ 10 9 (by decide) q19,←ccut] at rec19
    exact rec19.symm.trans prior.cut19nine
  have p20:=edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have rec20:=highCarryAt_eq (rows.getD (base+20) []) (scalarCarry (base+20)) 9
    (by rw [p20.1]; omega)
  have gate20 : ((early20 x.val a.val b.val c.val).getD 9 0+d.val)/10=0 := by
    rw [take_value _ _ 10 9 (by decide) q20,←dcut] at rec20
    exact rec20.symm.trans cut20
  have target' : (early21 x.val a.val b.val c.val d.val).getD 8 0=16 ∨
      (early21 x.val a.val b.val c.val d.val).getD 8 0=18 := by
    simpa only [take_value _ _ 9 8 (by decide) q21] using target
  have forced:=early_certificate x a b c d gate17 gate18 gate19 gate20 target'
  exact ⟨x,a,b,c,d,{
    prior:=prior,xval:=xval,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut
    old20cut9:=cut20,q17:=q17,q18:=q18,q19:=q19,q20:=q20,q21:=q21
    gate17:=gate17,gate18:=gate18,gate19:=gate19,gate20:=gate20
    tenth_one:=forced.1,cut19zero:=forced.2 }⟩

theorem caps_phase16_tenth_three_twelve_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (value : (rows.getD (base+16) []).getD 9 0=3 ∨
      (rows.getD (base+16) []).getD 9 0=12) :
    11≤width ∧ 2≤(rows.getD (base+17) []).getD 9 0 := by
  have hw11 : 11≤width := by
    by_cases enough : 11≤width
    · exact enough
    · have width10 : width=10 := by omega
      have physical:=caps_scalar_tail width rows hc (base+16)
        (phase_lt base 16 hb (by decide))
      rw [width10] at physical
      change (rows.getD (base+16) []).getD 9 0=scalar (base+16) at physical
      have scalar16 : scalar (base+16)=2 ∨ scalar (base+16)=8 ∨ scalar (base+16)=14 := by
        rcases hb with hb | hb | hb
        · exact Or.inl (by subst base; rfl)
        · exact Or.inr (Or.inl (by subst base; rfl))
        · exact Or.inr (Or.inr (by subst base; rfl))
      omega
  have ht17 : base+17<240 := phase_lt base 17 hb (by decide)
  have nt : (base+16+1)%240=base+17 := by omega
  have e16 : edgeB width (base+16) (rows.getD (base+16) []) (rows.getD (base+17) [])=true := by
    simpa only [nt] using actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide))
  have p16:=edge_ports width (base+16) _ _ e16
  have cb:=p16.2.2.2.2.1 10
  have bits : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 ∨
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=1 := by omega
  have digit : 2≤highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 := by
    rw [highDigitAt_eq _ _ 9 (by rw [p16.1]; omega)]
    rcases value with hv | hv <;> rcases bits with hcarry | hcarry <;>
      simp only [hv,hcarry] <;> decide
  have clk : clock (base+16)=1 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have adv : advance (base+16)=1 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have cell:=moving_cell width (base+16) _ _ e16 clk adv 9 (by omega)
  exact ⟨hw11,by omega⟩

theorem caps_phase13_matched_source_tenth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (prior : Terminal13SevenTenThirteenFourteenNinth.JointProfile rows base) :
    11≤width ∧
    ((rows.getD (base+16) []).getD 9 0=3 ∨ (rows.getD (base+16) []).getD 9 0=12) ∧
    2≤(rows.getD (base+17) []).getD 9 0 := by
  obtain ⟨i,z,a,b,c,d,p⟩:=prior.source
  have target : (Terminal13SevenTenThirteenFourteenNinth.source17 i.val z.val a.val b.val c.val d.val).getD 8 0=9 :=
    (take_value _ _ 9 8 (by decide) p.q17).symm.trans prior.ninth17
  have selection:=source_tenth_values i z a b c d p.gate13 p.gate15 target
  have physical : (rows.getD (base+16) []).getD 9 0=3 ∨
      (rows.getD (base+16) []).getD 9 0=12 := by
    simpa only [take_value _ _ 10 9 (by decide) p.q16] using selection
  have lower:=caps_phase16_tenth_three_twelve_lower width rows hc base hb hw physical
  exact ⟨lower.1,physical,lower.2⟩

theorem caps_phase21_four_matched_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (prior : Terminal13SevenTenThirteenFourteenNinth.JointProfile rows base)
    (t : Fin 19) (a b c d e : Fin 2)
    (ret : Terminal13SevenTenThirteenFourFiveReturn.ReturnProfile rows base t a b c d e)
    (four : (rows.getD (base+21) []).getD 7 0=4) : False := by
  have t4 : t.val=4 := ret.prior.tval.trans four
  have fixed : a.val=1 ∧ b.val=1 ∧ c.val=0 ∧ e.val=1 := by
    rcases ret.selected with h | h
    · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
    · omega
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,4] := by
    simpa only [t4] using ret.prior.q21
  obtain ⟨y,A,B,C,D,E,K,late⟩:=caps_phase21_four_ninth_profile
    width rows hc base hb (by omega) q21
    (ret.prior.acut.symm.trans fixed.1)
    (ret.prior.bcut.symm.trans fixed.2.1)
    (ret.prior.ccut.symm.trans fixed.2.2.1)
    (ret.ecut.symm.trans fixed.2.2.2)
  have values:=late_values y.val A.val C.val K.val
    ((rows.getD (base+25) []).getD 7 0) E.val late.selected
  have target : (rows.getD (base+21) []).getD 8 0=16 ∨
      (rows.getD (base+21) []).getD 8 0=18 := by
    simpa only [late.yval] using values.1
  obtain ⟨x,F,G,H,I,early⟩:=caps_phase17_four_target_tenth_profile
    width rows hc base hb hw prior four target
  have lower:=caps_phase13_matched_source_tenth_lower width rows hc base hb hw prior
  have tenth_one : (rows.getD (base+17) []).getD 9 0=1 :=
    early.xval.symm.trans early.tenth_one
  have lower17:=lower.2.2
  omega

structure FiveProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal13SevenTenThirteenFourteenNinth.JointProfile rows base
  return_history : ∃ t : Fin 19, ∃ a b c d e : Fin 2,
    Terminal13SevenTenThirteenFourFiveReturn.ReturnProfile rows base t a b c d e
  width_eleven : 11≤width
  tenth16 : (rows.getD (base+16) []).getD 9 0=3 ∨
    (rows.getD (base+16) []).getD 9 0=12
  tenth17_lower : 2≤(rows.getD (base+17) []).getD 9 0
  eighth21 : (rows.getD (base+21) []).getD 7 0=5
  cut21eight : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0
  cut20nine : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,5]
  q25 : (rows.getD (base+25) []).take 7=
    [8,12,14,13,9,9,11+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8]
  seventh25 : (rows.getD (base+25) []).getD 6 0=
    11+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  seventh25_values : (rows.getD (base+25) []).getD 6 0=11 ∨
    (rows.getD (base+25) []).getD 6 0=12

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenFourFiveReturn.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    FiveProfile width rows base

theorem caps_low11_phase13_seven_ten_thirteen_twenty_one_four_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenFourFiveReturn.caps_low11_phase13_seven_ten_thirteen_four_five_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,nine_high:=?_ }
  intro fifth25 cut25
  have old:=prior.prior.nine_high fifth25 cut25
  obtain ⟨t,a,b,c,d,e,ret⟩:=prior.nine_high fifth25 cut25
  have hw10:=(Terminal13SevenTenThirteenNineHighSixth.caps_low11_phase13_seven_ten_thirteen_nine_high_nine_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25).1
  have lower:=caps_phase13_matched_source_tenth_lower width rows hc base hb hw10 old
  have five : (rows.getD (base+21) []).getD 7 0=5 := by
    rcases old.selected with h | h
    · exact False.elim (caps_phase21_four_matched_excluded width rows hc base hb hw10
        old t a b c d e ret h.2.1)
    · exact h.2.1
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0 := by
    rcases old.selected with h | h <;> omega
  have cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1 := by
    have formula:=old.eighth21
    omega
  have t5 : t.val=5 := ret.prior.tval.trans five
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,7,5] := by
    simpa only [t5] using ret.prior.q21
  have q25 : (rows.getD (base+25) []).take 7=
      [8,12,14,13,9,9,11+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8] := by
    simpa only [ret.prior.ccut] using (ret.five_rows t5).2
  have seventh25 : (rows.getD (base+25) []).getD 6 0=
      11+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := by
    rcases ret.selected with h | h
    · omega
    · simpa only [ret.prior.ccut] using h.2.2
  have values : (rows.getD (base+25) []).getD 6 0=11 ∨
      (rows.getD (base+25) []).getD 6 0=12 := by
    have cb:=c.isLt
    have actual_c:=ret.prior.ccut
    omega
  exact {
    prior:=old,return_history:=⟨t,a,b,c,d,e,ret⟩
    width_eleven:=lower.1,tenth16:=lower.2.1,tenth17_lower:=lower.2.2
    eighth21:=five,cut21eight:=cut21,cut20nine:=cut20,q21:=q21,q25:=q25
    seventh25:=seventh25,seventh25_values:=values }

theorem caps_low11_phase13_seven_ten_thirteen_twenty_one_four_closed_ports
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
    11≤width ∧ 2≤(rows.getD (base+17) []).getD 9 0 ∧
    (rows.getD (base+21) []).getD 7 0=5 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0 ∧
    highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1 ∧
    ((rows.getD (base+25) []).getD 6 0=11 ∨ (rows.getD (base+25) []).getD 6 0=12) ∧
    (rows.getD (base+25) []).getD 6 0=
      11+highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := by
  have p:=(caps_low11_phase13_seven_ten_thirteen_twenty_one_four_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).nine_high fifth25 cut25
  exact ⟨p.width_eleven,p.tenth17_lower,p.eighth21,p.cut21eight,p.cut20nine,
    p.seventh25_values,p.seventh25⟩

#print axioms caps_phase21_four_ninth_profile
#print axioms caps_phase17_four_target_tenth_profile
#print axioms caps_phase16_tenth_three_twelve_lower
#print axioms caps_phase13_matched_source_tenth_lower
#print axioms caps_phase21_four_matched_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_twenty_one_four_closed_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_twenty_one_four_closed_ports
end W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosed
