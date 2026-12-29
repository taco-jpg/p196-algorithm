import P196.W20ScalarT240.Terminal13SevenTenThirteenNineHighEarlyAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNineHighSixthActual

namespace W20ScalarT240.Terminal13SevenTenThirteenNineHighEarly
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

structure LateProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (a b c d : Fin 2) : Prop where
  tval : t.val=(rows.getD (base+21) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7
  q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,t.val]
  q22 : (rows.getD (base+22) []).take 7=late22 t.val a.val
  q23 : (rows.getD (base+23) []).take 7=late23 t.val a.val b.val
  q24 : (rows.getD (base+24) []).take 7=late24 t.val a.val b.val c.val
  q25 : (rows.getD (base+25) []).take 6=late25 t.val a.val b.val c.val d.val
  gate21 : (t.val+a.val)/10=0
  gate23 : ((late23 t.val a.val b.val).getD 6 0+c.val)/10=0
  exit25 : (late25 t.val a.val b.val c.val d.val).getD 5 0=9
  selected : LateCases t.val a.val b.val c.val

theorem caps_phase21_six_zero_ninth_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (entry21 : (rows.getD (base+21) []).take 6=[9,5,13,7,8,6])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0)
    (sixth25 : (rows.getD (base+25) []).getD 5 0=9) :
    ∃ t : Fin 19, ∃ a b c d : Fin 2, LateProfile rows base t a b c d := by
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let t0 := (rows.getD (base+21) []).getD 6 0
  have q21raw : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,t0] :=
    (take_succ_getD _ 6 (by rw [p21.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [t0]) entry21)
  have tb : t0≤18 := p21.2.2.1 t0 (List.mem_of_mem_take (by rw [q21raw]; simp))
  let t : Fin 19 := ⟨t0,Nat.lt_succ_of_le tb⟩
  have tval : t.val=(rows.getD (base+21) []).getD 6 0 := rfl
  have q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,t.val] := q21raw
  obtain ⟨a,ad,e21⟩:=caps_forward_prefix width rows hc base hb
    21 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7 := ad
  have q22 : (rows.getD (base+22) []).take 7=late22 t.val a.val := by
    change (rows.getD (base+22) []).take 7=
      (step 21 ((rows.getD (base+21) []).take 7) a.val).take 7 at e21
    simpa only [q21,late22] using e21
  obtain ⟨b,bd,e22⟩:=caps_forward_prefix width rows hc base hb
    22 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7 := bd
  have q23 : (rows.getD (base+23) []).take 7=late23 t.val a.val b.val := by
    change (rows.getD (base+23) []).take 7=
      (step 22 ((rows.getD (base+22) []).take 7) b.val).take 7 at e22
    simpa only [q22,late23] using e22
  obtain ⟨c,cd,e23⟩:=caps_forward_prefix width rows hc base hb
    23 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7 := cd
  have q24 : (rows.getD (base+24) []).take 7=late24 t.val a.val b.val c.val := by
    change (rows.getD (base+24) []).take 7=
      (step 23 ((rows.getD (base+23) []).take 7) c.val).take 7 at e23
    simpa only [q23,late24] using e23
  obtain ⟨d,dd,e24⟩:=caps_forward_prefix width rows hc base hb
    24 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7 := dd
  have q25 : (rows.getD (base+25) []).take 6=late25 t.val a.val b.val c.val d.val := by
    change (rows.getD (base+25) []).take 6=
      (step 24 ((rows.getD (base+24) []).take 7) d.val).take 6 at e24
    simpa only [q24,late25] using e24
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=
      (t.val+highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7)/10 := by
    simpa only [tval] using highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 6 (by rw [p21.1]; omega)
  have gate21 : (t.val+a.val)/10=0 := by
    rw [←acut] at rec21
    exact rec21.symm.trans cut21
  have p23:=edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have value23:=take_value _ _ 7 6 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=
      ((rows.getD (base+23) []).getD 6 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [p23.1]; omega)
  have gate23 : ((late23 t.val a.val b.val).getD 6 0+c.val)/10=0 := by
    rw [value23,←ccut] at rec23
    exact rec23.symm.trans cut23
  have exit25 : (late25 t.val a.val b.val c.val d.val).getD 5 0=9 :=
    (take_value _ _ 6 5 (by decide) q25).symm.trans sixth25
  exact ⟨t,a,b,c,d,{
    tval:=tval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut
    q21:=q21, q22:=q22, q23:=q23, q24:=q24, q25:=q25
    gate21:=gate21, gate23:=gate23, exit25:=exit25
    selected:=late_certificate t a b c d gate21 gate23 exit25 }⟩

structure ForwardProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) (t : Fin 19) (e : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+17) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8
  tval : t.val=(rows.getD (base+21) []).getD 6 0
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7
  q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,x.val]
  q18 : (rows.getD (base+18) []).take 8=early18 x.val a.val
  q19 : (rows.getD (base+19) []).take 8=early19 x.val a.val b.val
  q20 : (rows.getD (base+20) []).take 8=early20 x.val a.val b.val c.val
  q21 : (rows.getD (base+21) []).take 7=early21 x.val a.val b.val c.val d.val
  gate17 : (x.val+a.val)/10=1
  gate19 : ((early19 x.val a.val b.val).getD 7 0+c.val)/10=0
  tlink : (early21 x.val a.val b.val c.val d.val).getD 6 0=t.val
  selected : EarlyCases x.val a.val b.val c.val d.val t.val e.val

theorem caps_phase17_seventeen_nine_high_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (entry17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=0)
    (bounds17 : 9≤(rows.getD (base+17) []).getD 7 0 ∧
      (rows.getD (base+17) []).getD 7 0≤16)
    (t : Fin 19) (e f g h : Fin 2) (late : LateProfile rows base t e f g h) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ForwardProfile rows base x a b c d t e := by
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let x0 := (rows.getD (base+17) []).getD 7 0
  have q17raw : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,x0] :=
    (take_succ_getD _ 7 (by rw [p17.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [x0]) entry17)
  have xb : x0≤18 := p17.2.2.1 x0 (List.mem_of_mem_take (by rw [q17raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+17) []).getD 7 0 := rfl
  have q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,x.val] := q17raw
  obtain ⟨a,ad,e17⟩:=caps_forward_prefix width rows hc base hb
    17 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := ad
  have q18 : (rows.getD (base+18) []).take 8=early18 x.val a.val := by
    change (rows.getD (base+18) []).take 8=
      (step 17 ((rows.getD (base+17) []).take 8) a.val).take 8 at e17
    simpa only [q17,early18] using e17
  obtain ⟨b,bd,e18⟩:=caps_forward_prefix width rows hc base hb
    18 (by decide) 8 (by decide) hw 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8 := bd
  have q19 : (rows.getD (base+19) []).take 8=early19 x.val a.val b.val := by
    change (rows.getD (base+19) []).take 8=
      (step 18 ((rows.getD (base+18) []).take 8) b.val).take 8 at e18
    simpa only [q18,early19] using e18
  obtain ⟨c,cd,e19⟩:=caps_forward_prefix width rows hc base hb
    19 (by decide) 8 (by decide) hw 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8 := cd
  have q20 : (rows.getD (base+20) []).take 8=early20 x.val a.val b.val c.val := by
    change (rows.getD (base+20) []).take 8=
      (step 19 ((rows.getD (base+19) []).take 8) c.val).take 8 at e19
    simpa only [q19,early20] using e19
  obtain ⟨d,dd,e20⟩:=caps_forward_prefix width rows hc base hb
    20 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8 := dd
  have q21 : (rows.getD (base+21) []).take 7=early21 x.val a.val b.val c.val d.val := by
    change (rows.getD (base+21) []).take 7=
      (step 20 ((rows.getD (base+20) []).take 8) d.val).take 7 at e20
    simpa only [q20,early21] using e20
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=
      (x.val+highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)/10 := by
    simpa only [xval] using highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 7 (by rw [p17.1]; omega)
  have gate17 : (x.val+a.val)/10=1 := by
    rw [←acut] at rec17
    exact rec17.symm.trans cut17
  have p19:=edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have value19:=take_value _ _ 8 7 (by decide) q19
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=
      ((rows.getD (base+19) []).getD 7 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [p19.1]; omega)
  have gate19 : ((early19 x.val a.val b.val).getD 7 0+c.val)/10=0 := by
    rw [value19,←ccut] at rec19
    exact rec19.symm.trans cut19
  have tlink : (early21 x.val a.val b.val c.val d.val).getD 6 0=t.val :=
    (take_value _ _ 7 6 (by decide) q21).symm.trans late.tval.symm
  have allowed : Allowed21 ((early21 x.val a.val b.val c.val d.val).getD 6 0) e.val := by
    rw [tlink]
    exact late_values _ _ _ _ late.selected
  have chosen:=early_certificate x a b c d e
    (by simpa only [xval] using bounds17.1)
    (by simpa only [xval] using bounds17.2) gate17 gate19 allowed
  have selected : EarlyCases x.val a.val b.val c.val d.val t.val e.val := by
    simpa only [tlink] using chosen
  exact ⟨x,a,b,c,d,{
    xval:=xval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut
    tval:=late.tval, ecut:=late.acut, q17:=q17, q18:=q18, q19:=q19, q20:=q20, q21:=q21
    gate17:=gate17, gate19:=gate19, tlink:=tlink, selected:=selected }⟩

private theorem retained_seventeen_prefix
    (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (p : Terminal13SevenTenThirteenSeventeen.ActualProfile width rows base k11) :
    (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17] := by
  obtain ⟨j,i,p0,q,r,s,t,x,y,b,c,d,a,l,u,old⟩:=p.prior.prior
  obtain ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,future⟩:=old.prior.prior.prior
  have value17 : (rows.getD (base+17) []).getD 6 0=17+zf.val :=
    take_value _ _ 7 6 (by decide) future.late.q17
  have zero : zf.val=0 := by
    have fixed:=p.prior.seventh17
    omega
  simpa only [zero,Nat.add_zero] using future.late.q17

structure NineHighProfile (rows : List (List Nat)) (base : Nat) : Prop where
  cut19_seven : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=0
  cut21_six : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=0
  cut23_six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0
  q21 : (rows.getD (base+21) []).take 6=[9,5,13,7,8,6]
  sixth25 : (rows.getD (base+25) []).getD 5 0=9
  joint : ∃ y : Fin 19, ∃ a0 b0 c0 d0 e0 : Fin 2,
    Terminal13SevenTenThirteenSeventeen.EarlyProfile rows base y a0 b0 c0 d0 e0 ∧
    ∃ t : Fin 19, ∃ e f g h : Fin 2, LateProfile rows base t e f g h ∧
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ForwardProfile rows base x a b c d t e ∧
      SourceCases y.val a0.val c0.val x.val a.val

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenNineHighSixth.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    NineHighProfile rows base

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenNineHighSixth.caps_low11_phase13_seven_ten_thirteen_nine_high_nine_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  obtain ⟨z,az,bz,cz,dz,tail,_exit,forced⟩:=prior.nine_high fifth25 cut25
  have fixed25 : (rows.getD (base+25) []).getD 5 0=9 :=
    tail.zval.symm.trans forced.1
  have old : Terminal13SevenTenThirteenSeventeen.ActualProfile width rows base k11 :=
    prior.prior.prior.prior.prior
  obtain ⟨g0,seed,early0,rest⟩:=old.joint
  obtain ⟨i0,j0,c0,d0,p0,a0,b0,z0,middle,retained⟩:=rest
  have value25 : (rows.getD (base+25) []).getD 4 0=
      Terminal13SevenTenThirteenSeventeen.fifth25 g0.val i0.val c0.val :=
    take_value _ _ 5 4 (by decide) retained.q25
  have vv : Terminal13SevenTenThirteenSeventeen.fifth25 g0.val i0.val c0.val=9 :=
    value25.symm.trans fifth25
  change 9+4*g0.val+2*i0.val+c0.val=9 at vv
  have zero : g0.val=0 ∧ i0.val=0 ∧ c0.val=0 := by omega
  have entry21 : (rows.getD (base+21) []).take 6=[9,5,13,7,8,6] := by
    simpa only [Terminal13SevenTenThirteenSeventeen.source21,zero.1,Nat.add_zero] using seed.q21
  have cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=0 :=
    seed.gcut.symm.trans zero.1
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 :=
    middle.ccut.symm.trans zero.2.2
  obtain ⟨t,e,f,g,h,late⟩:=caps_phase21_six_zero_ninth_late_profile
    width rows hc base hb (Nat.le_trans (by decide) old.width_ten)
    entry21 old.cut21_six cut23 fixed25
  have entry17:=retained_seventeen_prefix width rows base k11 old
  obtain ⟨x,a,b,c,d,forward⟩:=caps_phase17_seventeen_nine_high_early_profile
    width rows hc base hb (Nat.le_trans (by decide) old.width_ten)
    entry17 seed.cut17_seven cut19 old.eighth17 t e f g h late
  obtain ⟨y,ay,byy,cy,dy,ey,early⟩:=early0
  have link17 : (Terminal13SevenTenThirteenSeventeen.row17 y.val ay.val byy.val cy.val dy.val).getD 7 0=x.val :=
    (take_value _ _ 8 7 (by decide) early.q17).symm.trans forward.xval.symm
  have same17 : ey.val=a.val := early.ecut.trans forward.acut.symm
  have compatible : EighthCases
      ((Terminal13SevenTenThirteenSeventeen.row17 y.val ay.val byy.val cy.val dy.val).getD 7 0) ey.val := by
    rw [link17,same17]
    exact early_values _ _ _ _ _ _ _ forward.selected
  have source:=source_certificate y ay byy cy dy ey early.selected.1 early.selected.2.1
    early.gate13 early.gate14 early.gate15 compatible
  have selected : SourceCases y.val ay.val cy.val x.val a.val := by
    simpa only [link17,same17] using source
  exact {
    cut19_seven:=cut19, cut21_six:=old.cut21_six, cut23_six:=cut23
    q21:=entry21, sixth25:=fixed25
    joint:=⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩ }

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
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
    10≤width ∧
    SourceCases ((rows.getD (base+13) []).getD 8 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)
      ((rows.getD (base+17) []).getD 7 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8) ∧
    EarlyCases ((rows.getD (base+17) []).getD 7 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)
      (highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8)
      (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8)
      ((rows.getD (base+21) []).getD 6 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7) := by
  have prior:=caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have high:=prior.nine_high fifth25 cut25
  obtain ⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩:=high.joint
  refine ⟨prior.prior.prior.prior.prior.prior.width_ten,?_,?_⟩
  · simpa only [early.yval,early.acut,early.ccut,forward.xval,forward.acut] using selected
  · simpa only [forward.xval,forward.acut,forward.bcut,forward.ccut,forward.dcut,forward.tval,forward.ecut] using forward.selected

#print axioms caps_phase21_six_zero_ninth_late_profile
#print axioms caps_phase17_seventeen_nine_high_early_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
end W20ScalarT240.Terminal13SevenTenThirteenNineHighEarly
