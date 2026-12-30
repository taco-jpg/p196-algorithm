import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosedActual

namespace W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosed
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

structure NinthProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+17) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,10,z.val]
  q18 : (rows.getD (base+18) []).take 9=ninth18 z.val a.val
  q19 : (rows.getD (base+19) []).take 9=ninth19 z.val a.val b.val
  q20 : (rows.getD (base+20) []).take 9=ninth20 z.val a.val b.val c.val
  q21 : (rows.getD (base+21) []).take 8=ninth21 z.val a.val b.val c.val d.val
  gate17 : (z.val+a.val)/10=1
  gate19 : ((ninth19 z.val a.val b.val).getD 8 0+c.val)/10=0
  gate20 : ((ninth20 z.val a.val b.val c.val).getD 8 0+d.val)/10=1
  gate21 : ((ninth21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1
  selected : NinthCases z.val a.val c.val
    ((ninth21 z.val a.val b.val c.val d.val).getD 7 0) e.val

theorem caps_phase17_eighth_ten_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,10])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=0)
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=1) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, NinthProfile rows base z a b c d e := by
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let z0 := (rows.getD (base+17) []).getD 8 0
  have q17raw : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,10,z0] :=
    (take_succ_getD _ 8 (by rw [p17.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry17)
  have zb : z0≤18 := p17.2.2.1 z0 (List.mem_of_mem_take (by rw [q17raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+17) []).getD 8 0 := rfl
  have q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,10,z.val] := q17raw
  obtain ⟨a,ad,e17⟩:=caps_forward_prefix width rows hc base hb
    17 (by decide) 9 (by decide) hw 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := ad
  have q18 : (rows.getD (base+18) []).take 9=ninth18 z.val a.val := by
    change (rows.getD (base+18) []).take 9=
      (step 17 ((rows.getD (base+17) []).take 9) a.val).take 9 at e17
    simpa only [q17,ninth18] using e17
  obtain ⟨b,bd,e18⟩:=caps_forward_prefix width rows hc base hb
    18 (by decide) 9 (by decide) hw 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9 := bd
  have q19 : (rows.getD (base+19) []).take 9=ninth19 z.val a.val b.val := by
    change (rows.getD (base+19) []).take 9=
      (step 18 ((rows.getD (base+18) []).take 9) b.val).take 9 at e18
    simpa only [q18,ninth19] using e18
  obtain ⟨c,cd,e19⟩:=caps_forward_prefix width rows hc base hb
    19 (by decide) 9 (by decide) hw 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9 := cd
  have q20 : (rows.getD (base+20) []).take 9=ninth20 z.val a.val b.val c.val := by
    change (rows.getD (base+20) []).take 9=
      (step 19 ((rows.getD (base+19) []).take 9) c.val).take 9 at e19
    simpa only [q19,ninth20] using e19
  obtain ⟨d,dd,e20⟩:=caps_forward_prefix width rows hc base hb
    20 (by decide) 9 (by decide) hw 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9 := dd
  have q21 : (rows.getD (base+21) []).take 8=ninth21 z.val a.val b.val c.val d.val := by
    change (rows.getD (base+21) []).take 8=
      (step 20 ((rows.getD (base+20) []).take 9) d.val).take 8 at e20
    simpa only [q20,ninth21] using e20
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let e0 := highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  have eb : e0≤1 := highCarryAt_le_one _ _ 8 p21.2.2.1 (scalarCarry_le_one _)
  let e : Fin 2 := ⟨e0,Nat.lt_succ_of_le eb⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8 := rfl
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=
      (z.val+highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9)/10 := by
    simpa only [zval] using highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 8 (by rw [p17.1]; omega)
  have gate17 : (z.val+a.val)/10=1 := by
    rw [←acut] at rec17
    exact rec17.symm.trans cut17
  have p19:=edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=
      ((rows.getD (base+19) []).getD 8 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [p19.1]; omega)
  have gate19 : ((ninth19 z.val a.val b.val).getD 8 0+c.val)/10=0 := by
    rw [take_value _ _ 9 8 (by decide) q19,←ccut] at rec19
    exact rec19.symm.trans cut19
  have p20:=edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have rec20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8=
      ((rows.getD (base+20) []).getD 8 0+
        highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [p20.1]; omega)
  have gate20 : ((ninth20 z.val a.val b.val c.val).getD 8 0+d.val)/10=1 := by
    rw [take_value _ _ 9 8 (by decide) q20,←dcut] at rec20
    exact rec20.symm.trans cut20
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=
      ((rows.getD (base+21) []).getD 7 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [p21.1]; omega)
  have gate21 : ((ninth21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1 := by
    rw [take_value _ _ 8 7 (by decide) q21,←ecut] at rec21
    exact rec21.symm.trans cut21
  exact ⟨z,a,b,c,d,e,{
    zval:=zval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut, ecut:=ecut
    q17:=q17, q18:=q18, q19:=q19, q20:=q20, q21:=q21
    gate17:=gate17, gate19:=gate19, gate20:=gate20, gate21:=gate21
    selected:=ninth_certificate z a b c d e gate17 gate19 gate20 gate21 }⟩

theorem caps_low11_phase13_seven_ten_thirteen_eighth_ten_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (eighth17 : (rows.getD (base+17) []).getD 7 0=10) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, NinthProfile rows base z a b c d e := by
  have prior:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have high:=prior.nine_high fifth25 cut25
  obtain ⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩:=high.joint
  have x10 : x.val=10 := forward.xval.trans eighth17
  have ports : a.val=1 ∧ c.val=0 ∧ d.val=1 ∧ e.val=1 := by
    rcases forward.selected with h | h | h <;> omega
  have entry17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,10] := by
    simpa only [x10] using forward.q17
  exact caps_phase17_eighth_ten_ninth_profile width rows hc base hb
    (Nat.le_trans (by decide) prior.prior.prior.prior.prior.prior.width_ten)
    entry17 (forward.acut.symm.trans ports.1)
    (forward.ccut.symm.trans ports.2.1) (forward.dcut.symm.trans ports.2.2.1)
    (forward.ecut.symm.trans ports.2.2.2)

theorem caps_low11_phase13_seven_ten_thirteen_ninth_twelve_tenth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=12) :
    (rows.getD (base+13) []).getD 9 0≤15 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩:=
    Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨oldY,old⟩:=prior.prior.incoming
  have image_value :
      (Terminal13SevenTenThirteenIncoming.image9 k11 j i
        p.val q.val r.val s.val t.val l.val).getD 8 0=12 :=
    (take_value _ _ 9 8 (by decide) prior.q13).symm.trans ninth13
  have selected := incoming_tenth_select k11 j i
    p.val q.val r.val s.val t.val b.val d.val a.val l.val
    (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ l.isLt) old.prior.pcase old.prior.qcase
    prior.prior.rcase prior.incoming_ninth prior.cut9 image_value
  by_cases hw : 11≤width
  · have p12:=edge_ports width (base+12) _ _
      (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
    let v0 := (rows.getD (base+12) []).getD 10 0
    have q12eleven : (rows.getD (base+12) []).take 11=
        Terminal13SevenTenThirteenNinthFourteenClosed.source11
          k11 j i p.val q.val r.val s.val t.val v0 := by
      have append := take_succ_getD (rows.getD (base+12) []) 10 (by rw [p12.1]; omega)
      rw [prior.q12] at append
      exact append
    obtain ⟨e,ed,e12⟩:=caps_forward_prefix width rows hc base hb
      12 (by decide) 11 (by decide) hw 10 (by decide)
    have ecut : e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 := ed
    have q13ten : (rows.getD (base+13) []).take 10=
        Terminal13SevenTenThirteenNinthFourteenClosed.image10
          k11 j i p.val q.val r.val s.val t.val v0 e.val := by
      change (rows.getD (base+13) []).take 10=
        (step 12 ((rows.getD (base+12) []).take 11) e.val).take 10 at e12
      simpa only [q12eleven,Terminal13SevenTenThirteenNinthFourteenClosed.image10] using e12
    have rec12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=
        (v0+highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11)/10 := by
      exact highCarryAt_eq _ _ 10 (by rw [p12.1]; omega)
    have cut10 : l.val=(v0+e.val)/10 := by
      rw [←prior.lcut,←ecut] at rec12
      exact rec12
    have upper:=image10_upper k11 j i p.val q.val r.val s.val t.val v0 e.val l.val
      (Nat.le_of_lt_succ l.isLt) selected cut10
    rw [take_value _ _ 10 9 (by decide) q13ten]
    exact upper
  · have eq10 : width=10 := by have hw10:=prior.prior.width_ten; omega
    subst width
    have tail12:=caps_scalar_tail 10 rows hc (base+12) (phase_lt base 12 hb (by decide))
    have tail13:=caps_scalar_tail 10 rows hc (base+13) (phase_lt base 13 hb (by decide))
    change (rows.getD (base+12) []).getD 9 0=scalar (base+12) at tail12
    change (rows.getD (base+13) []).getD 9 0=scalar (base+13) at tail13
    exact physical_ten_upper base t.val _ hb selected (prior.tval.trans tail12) tail13

structure TwelveProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+13) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,12,z.val]
  q14 : (rows.getD (base+14) []).take 10=twelve14 z.val a.val
  q15 : (rows.getD (base+15) []).take 10=twelve15 z.val a.val b.val
  q16 : (rows.getD (base+16) []).take 10=twelve16 z.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 9=twelve17 z.val a.val b.val c.val d.val
  upper : z.val≤15
  gate13 : (z.val+a.val)/10=1
  gate15 : ((twelve15 z.val a.val b.val).getD 9 0+c.val)/10=1
  gate17 : ((twelve17 z.val a.val b.val c.val d.val).getD 8 0+e.val)/10=1
  exit_upper : (twelve17 z.val a.val b.val c.val d.val).getD 8 0≤10

theorem caps_phase13_ninth_twelve_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,12])
    (upper : (rows.getD (base+13) []).getD 9 0≤15)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, TwelveProfile rows base z a b c d e := by
  have p13:=edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let z0 := (rows.getD (base+13) []).getD 9 0
  have q13raw : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,12,z0] :=
    (take_succ_getD _ 9 (by rw [p13.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry13)
  have zb : z0≤18 := p13.2.2.1 z0 (List.mem_of_mem_take (by rw [q13raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,12,z.val] := q13raw
  obtain ⟨a,ad,e13⟩:=caps_forward_prefix width rows hc base hb
    13 (by decide) 10 (by decide) hw 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 := ad
  have q14 : (rows.getD (base+14) []).take 10=twelve14 z.val a.val := by
    change (rows.getD (base+14) []).take 10=
      (step 13 ((rows.getD (base+13) []).take 10) a.val).take 10 at e13
    simpa only [q13,twelve14] using e13
  obtain ⟨b,bd,e14⟩:=caps_forward_prefix width rows hc base hb
    14 (by decide) 10 (by decide) hw 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 := bd
  have q15 : (rows.getD (base+15) []).take 10=twelve15 z.val a.val b.val := by
    change (rows.getD (base+15) []).take 10=
      (step 14 ((rows.getD (base+14) []).take 10) b.val).take 10 at e14
    simpa only [q14,twelve15] using e14
  obtain ⟨c,cd,e15⟩:=caps_forward_prefix width rows hc base hb
    15 (by decide) 10 (by decide) hw 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 := cd
  have q16 : (rows.getD (base+16) []).take 10=twelve16 z.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 10=
      (step 15 ((rows.getD (base+15) []).take 10) c.val).take 10 at e15
    simpa only [q15,twelve16] using e15
  obtain ⟨d,dd,e16⟩:=caps_forward_prefix width rows hc base hb
    16 (by decide) 10 (by decide) hw 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := dd
  have q17 : (rows.getD (base+17) []).take 9=twelve17 z.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 9=
      (step 16 ((rows.getD (base+16) []).take 10) d.val).take 9 at e16
    simpa only [q16,twelve17] using e16
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  have eb : e0≤1 := highCarryAt_le_one _ _ 9 p17.2.2.1 (scalarCarry_le_one _)
  let e : Fin 2 := ⟨e0,Nat.lt_succ_of_le eb⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := rfl
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=
      (z.val+highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10)/10 := by
    simpa only [zval] using highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13)) 9 (by rw [p13.1]; omega)
  have gate13 : (z.val+a.val)/10=1 := by
    rw [←acut] at rec13
    exact rec13.symm.trans cut13
  have p15:=edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=
      ((rows.getD (base+15) []).getD 9 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10)/10 :=
    highCarryAt_eq _ _ 9 (by rw [p15.1]; omega)
  have gate15 : ((twelve15 z.val a.val b.val).getD 9 0+c.val)/10=1 := by
    rw [take_value _ _ 10 9 (by decide) q15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=
      ((rows.getD (base+17) []).getD 8 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9)/10 :=
    highCarryAt_eq _ _ 8 (by rw [p17.1]; omega)
  have gate17 : ((twelve17 z.val a.val b.val c.val d.val).getD 8 0+e.val)/10=1 := by
    rw [take_value _ _ 9 8 (by decide) q17,←ecut] at rec17
    exact rec17.symm.trans cut17
  have bound : z.val≤15 := by simpa only [zval] using upper
  exact ⟨z,a,b,c,d,e,{
    zval:=zval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut, ecut:=ecut
    q13:=q13, q14:=q14, q15:=q15, q16:=q16, q17:=q17
    upper:=bound, gate13:=gate13, gate15:=gate15, gate17:=gate17
    exit_upper:=twelve_exit_upper z a b c d e bound gate13 gate15 gate17 }⟩

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=12) : False := by
  have ports:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25
  have source :
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=1 ∧
      (rows.getD (base+17) []).getD 7 0=10 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1 := by
    rcases ports.2.1 with h | h | h | h | h | h <;> omega
  obtain ⟨z17,a17,b18,c19,d20,e21,tail⟩:=
    caps_low11_phase13_seven_ten_thirteen_eighth_ten_ninth_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 source.2.2.1
  have lower : 12≤(rows.getD (base+17) []).getD 8 0 := by
    rw [←tail.zval]
    exact ninth_lower _ _ _ _ _ tail.selected
  have upper:=caps_low11_phase13_seven_ten_thirteen_ninth_twelve_tenth_upper
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13
  have oldrows:=Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_rows
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,12] := by
    simpa only [ninth13] using oldrows.1
  obtain ⟨z,a,b,c,d,e,forward⟩:=caps_phase13_ninth_twelve_tenth_profile
    width rows hc base hb ports.1 entry13 upper source.1 source.2.1 source.2.2.2
  have upper17 : (rows.getD (base+17) []).getD 8 0≤10 := by
    rw [take_value _ _ 9 8 (by decide) forward.q17]
    exact forward.exit_upper
  omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenNinthFourteenClosed.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    (rows.getD (base+13) []).getD 8 0≠12

theorem caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenNinthFourteenClosed.caps_low11_phase13_seven_ten_thirteen_nine_high_refined_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25 ninth13
  exact caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_twelve_excluded
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 ninth13

theorem caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_ports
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
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1 ∧
    (rows.getD (base+13) []).getD 8 0≤13 ∧
    (rows.getD (base+13) []).getD 8 0≠12 := by
  have prior:=caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have bounds:=prior.prior.nine_high fifth25 cut25
  exact ⟨bounds.1,bounds.2,prior.nine_high fifth25 cut25⟩

#print axioms caps_phase17_eighth_ten_ninth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_eighth_ten_ninth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_twelve_tenth_upper
#print axioms caps_phase13_ninth_twelve_tenth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_twelve_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_ports
end W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosed
