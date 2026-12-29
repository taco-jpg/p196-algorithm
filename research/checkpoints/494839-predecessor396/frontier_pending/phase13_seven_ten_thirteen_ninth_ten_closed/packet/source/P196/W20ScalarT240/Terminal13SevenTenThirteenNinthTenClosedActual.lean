import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosedActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosed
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

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t x y : Fin 19) (b c d a l u : Fin 2)
    (v : Fin 19) (f : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenIncoming.ActualProfile
    width rows base k j i p q r s t x y b c d a l u
  width_eleven : 11≤width
  vval : v.val=(rows.getD (base+12) []).getD 10 0
  fcut : f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11
  q12 : (rows.getD (base+12) []).take 11=
    Terminal13SevenTenThirteenNinthFourteenClosed.source11
      k j i p.val q.val r.val s.val t.val v.val
  q13 : (rows.getD (base+13) []).take 10=
    Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k j i p.val q.val r.val s.val t.val v.val f.val
  cut10 : l.val=(v.val+f.val)/10
  tcase : t.val=3 ∨ t.val=12
  upper13 : (rows.getD (base+13) []).getD 9 0≤13

theorem caps_low11_phase13_seven_ten_thirteen_ninth_ten_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=10) :
    ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u : Fin 2,
      ∃ v : Fin 19, ∃ f : Fin 2,
        IncomingProfile width rows base k11 j i p q r s t x y b c d a l u v f := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩:=
    Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨oldY,old⟩:=prior.prior.incoming
  have image_value :
      (Terminal13SevenTenThirteenIncoming.image9 k11 j i
        p.val q.val r.val s.val t.val l.val).getD 8 0=10 :=
    (take_value _ _ 9 8 (by decide) prior.q13).symm.trans ninth13
  have tcase := incoming_tenth_select k11 j i
    p.val q.val r.val s.val t.val b.val d.val a.val l.val
    (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ l.isLt) old.prior.pcase old.prior.qcase
    prior.prior.rcase prior.incoming_ninth prior.cut9 image_value
  have hw : 11≤width := by
    by_cases next : 11≤width
    · exact next
    · have eq10 : width=10 := by have hw10:=prior.prior.width_ten; omega
      subst width
      have tail12:=caps_scalar_tail 10 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 9 0=scalar (base+12) at tail12
      exact False.elim (physical_ten base t.val hb tcase (prior.tval.trans tail12))
  have p12:=edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let v0 := (rows.getD (base+12) []).getD 10 0
  have q12raw : (rows.getD (base+12) []).take 11=
      Terminal13SevenTenThirteenNinthFourteenClosed.source11
        k11 j i p.val q.val r.val s.val t.val v0 := by
    have append := take_succ_getD (rows.getD (base+12) []) 10 (by rw [p12.1]; omega)
    rw [prior.q12] at append
    exact append
  have vb : v0≤18 := p12.2.2.1 v0
    (List.mem_of_mem_take (by rw [q12raw]; simp [Terminal13SevenTenThirteenNinthFourteenClosed.source11]))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have vval : v.val=(rows.getD (base+12) []).getD 10 0 := rfl
  have q12 : (rows.getD (base+12) []).take 11=
      Terminal13SevenTenThirteenNinthFourteenClosed.source11
        k11 j i p.val q.val r.val s.val t.val v.val := q12raw
  obtain ⟨f,fd,e12⟩:=caps_forward_prefix width rows hc base hb
    12 (by decide) 11 (by decide) hw 10 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 := fd
  have q13 : (rows.getD (base+13) []).take 10=
      Terminal13SevenTenThirteenNinthFourteenClosed.image10
        k11 j i p.val q.val r.val s.val t.val v.val f.val := by
    change (rows.getD (base+13) []).take 10=
      (step 12 ((rows.getD (base+12) []).take 11) f.val).take 10 at e12
    simpa only [q12,Terminal13SevenTenThirteenNinthFourteenClosed.image10] using e12
  have rec12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=
      (v.val+highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11)/10 := by
    simpa only [vval] using highCarryAt_eq (rows.getD (base+12) []) (scalarCarry (base+12)) 10 (by rw [p12.1]; omega)
  have cut10 : l.val=(v.val+f.val)/10 := by
    rw [←prior.lcut,←fcut] at rec12
    exact rec12
  have upper13 : (rows.getD (base+13) []).getD 9 0≤13 := by
    rw [take_value _ _ 10 9 (by decide) q13]
    exact image10_upper k11 j i p.val q.val r.val s.val t.val v.val f.val l.val
      (Nat.le_of_lt_succ l.isLt) tcase cut10
  exact ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,v,f,
    { prior:=prior, width_eleven:=hw, vval:=vval, fcut:=fcut, q12:=q12, q13:=q13
      cut10:=cut10, tcase:=tcase, upper13:=upper13 }⟩

theorem caps_phase12_three_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 11≤width)
    (tenth12 : (rows.getD (base+12) []).getD 9 0=3)
    (eleventh12 : (rows.getD (base+12) []).getD 10 0=9)
    (cut12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=1)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1) :
    False := by
  have p12:=edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  have bound : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 9≤1 :=
    lowCarryAt_le_one _ _ 9 p12.2.2.1 (leftLow_le_one _ _)
  have low10 : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 10=0 := by
    have recur:=lowCarryAt_succ (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 9 (by rw [p12.1]; omega)
    rw [tenth12] at recur
    omega
  have low11 : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 11=0 := by
    have recur:=lowCarryAt_succ (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 10 (by rw [p12.1]; omega)
    rw [eleventh12,low10] at recur
    exact recur
  have previous : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=0 := by
    rw [highDigitAt_eq _ _ 10 (by rw [p12.1]; omega),eleventh12,cut12]
    rfl
  have pred : (base+12)-1=base+11 := by omega
  have next11 : (base+11+1)%240=base+12 := by have bound12:=phase_lt base 12 hb (by decide); omega
  have next12 : (base+12+1)%240=base+13 := by have bound13:=phase_lt base 13 hb (by decide); omega
  have edge11 : edgeB width ((base+12)-1) (rows.getD (base+11) []) (rows.getD (base+12) [])=true := by
    rw [pred]
    simpa only [next11] using actual_edge width rows hc (base+11) (phase_lt base 11 hb (by decide))
  have edge12 : edgeB width (base+12) (rows.getD (base+12) []) (rows.getD (base+13) [])=true := by
    simpa only [next12] using actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide))
  have clock11 : clock ((base+12)-1)=0 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance11 : advance ((base+12)-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock12 : clock (base+12)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance12 : advance (base+12)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have target : highCarryAt (rows.getD (base+13) []) (scalarCarry ((base+12+1)%240)) (11-1)=1 := by
    simpa only [next12] using cut13
  exact MovingColumnTrap.moving_no_trap width (base+12)
    (rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])
    edge11 edge12 clock11 advance11 clock12 advance12
    11 (by decide) hw low11 cut12 target previous

theorem caps_low11_phase13_seven_ten_thirteen_ninth_ten_tenth_thirteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=10)
    (tenth13 : (rows.getD (base+13) []).getD 9 0=13)
    (high13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1) :
    False := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,v,f,inc⟩:=
    caps_low11_phase13_seven_ten_thirteen_ninth_ten_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13
  obtain ⟨oldY,old⟩:=inc.prior.prior.incoming
  have value : (Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k11 j i p.val q.val r.val s.val t.val v.val f.val).getD 9 0=13 :=
    (take_value _ _ 10 9 (by decide) inc.q13).symm.trans tenth13
  have forced:=incoming_thirteen_ports k11 j i
    p.val q.val r.val s.val t.val v.val b.val d.val l.val f.val
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ f.isLt)
    old.prior.pcase old.prior.qcase inc.prior.prior.rcase inc.prior.incoming_ninth
    inc.tcase inc.cut10 value
  exact caps_phase12_three_nine_high_excluded width rows hc base hb inc.width_eleven
    (inc.prior.tval.symm.trans forced.1) (inc.vval.symm.trans forced.2.1)
    (inc.fcut.symm.trans forced.2.2.2) high13

structure TenProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+13) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,10,z.val]
  q14 : (rows.getD (base+14) []).take 10=ten14 z.val a.val
  q15 : (rows.getD (base+15) []).take 10=ten15 z.val a.val b.val
  q16 : (rows.getD (base+16) []).take 10=ten16 z.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 9=ten17 z.val a.val b.val c.val d.val
  upper : z.val≤13
  gate13 : (z.val+a.val)/10=1
  gate15 : ((ten15 z.val a.val b.val).getD 9 0+c.val)/10=0
  later : NinthPort ((ten17 z.val a.val b.val c.val d.val).getD 8 0) e.val
  selected : TenCases z.val a.val c.val d.val
    ((ten17 z.val a.val b.val c.val d.val).getD 8 0) e.val

theorem caps_phase13_ninth_ten_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,10])
    (upper : (rows.getD (base+13) []).getD 9 0≤13)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0)
    (later : NinthPort ((rows.getD (base+17) []).getD 8 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9)) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, TenProfile rows base z a b c d e := by
  have p13:=edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let z0 := (rows.getD (base+13) []).getD 9 0
  have q13raw : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,10,z0] :=
    (take_succ_getD _ 9 (by rw [p13.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry13)
  have zb : z0≤18 := p13.2.2.1 z0 (List.mem_of_mem_take (by rw [q13raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,10,z.val] := q13raw
  obtain ⟨a,ad,e13⟩:=caps_forward_prefix width rows hc base hb
    13 (by decide) 10 (by decide) hw 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 := ad
  have q14 : (rows.getD (base+14) []).take 10=ten14 z.val a.val := by
    change (rows.getD (base+14) []).take 10=
      (step 13 ((rows.getD (base+13) []).take 10) a.val).take 10 at e13
    simpa only [q13,ten14] using e13
  obtain ⟨b,bd,e14⟩:=caps_forward_prefix width rows hc base hb
    14 (by decide) 10 (by decide) hw 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 := bd
  have q15 : (rows.getD (base+15) []).take 10=ten15 z.val a.val b.val := by
    change (rows.getD (base+15) []).take 10=
      (step 14 ((rows.getD (base+14) []).take 10) b.val).take 10 at e14
    simpa only [q14,ten15] using e14
  obtain ⟨c,cd,e15⟩:=caps_forward_prefix width rows hc base hb
    15 (by decide) 10 (by decide) hw 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 := cd
  have q16 : (rows.getD (base+16) []).take 10=ten16 z.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 10=
      (step 15 ((rows.getD (base+15) []).take 10) c.val).take 10 at e15
    simpa only [q15,ten16] using e15
  obtain ⟨d,dd,e16⟩:=caps_forward_prefix width rows hc base hb
    16 (by decide) 10 (by decide) hw 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := dd
  have q17 : (rows.getD (base+17) []).take 9=ten17 z.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 9=
      (step 16 ((rows.getD (base+16) []).take 10) d.val).take 9 at e16
    simpa only [q16,ten17] using e16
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
  have gate15 : ((ten15 z.val a.val b.val).getD 9 0+c.val)/10=0 := by
    rw [take_value _ _ 10 9 (by decide) q15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have value17 : (rows.getD (base+17) []).getD 8 0=(ten17 z.val a.val b.val c.val d.val).getD 8 0 :=
    take_value _ _ 9 8 (by decide) q17
  have joined : NinthPort ((ten17 z.val a.val b.val c.val d.val).getD 8 0) e.val := by
    simpa only [value17,←ecut] using later
  have bound : z.val≤13 := by simpa only [zval] using upper
  exact ⟨z,a,b,c,d,e,{ zval:=zval, acut:=acut, bcut:=bcut, ccut:=ccut, dcut:=dcut, ecut:=ecut
    q13:=q13, q14:=q14, q15:=q15, q16:=q16, q17:=q17
    upper:=bound, gate13:=gate13, gate15:=gate15, later:=joined
    selected:=ten_certificate z a b c d e bound gate13 gate15 joined }⟩

theorem caps_low11_phase13_seven_ten_thirteen_ninth_ten_tenth_eleven_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=10)
    (tenth13 : (rows.getD (base+13) []).getD 9 0=11)
    (zero13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0) :
    12≤width ∧ 7≤(rows.getD (base+13) []).getD 10 0 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,v,f,inc⟩:=
    caps_low11_phase13_seven_ten_thirteen_ninth_ten_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13
  obtain ⟨oldY,old⟩:=inc.prior.prior.incoming
  have value : (Terminal13SevenTenThirteenNinthFourteenClosed.image10
      k11 j i p.val q.val r.val s.val t.val v.val f.val).getD 9 0=11 :=
    (take_value _ _ 10 9 (by decide) inc.q13).symm.trans tenth13
  have vcase:=incoming_eleventh_select k11 j i
    p.val q.val r.val s.val t.val v.val b.val d.val l.val f.val
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ f.isLt)
    old.prior.pcase old.prior.qcase inc.prior.prior.rcase inc.prior.incoming_ninth
    inc.tcase inc.cut10 value
  have hw : 12≤width := by
    by_cases next : 12≤width
    · exact next
    · have eq11 : width=11 := by have hw11:=inc.width_eleven; omega
      subst width
      have tail12:=caps_scalar_tail 11 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 10 0=scalar (base+12) at tail12
      have base0:=physical_eleven_base base v.val hb vcase (inc.vval.trans tail12)
      subst base
      have tail13:=caps_scalar_tail 11 rows hc 13 (by decide)
      change (rows.getD 13 []).getD 10 0=16 at tail13
      have p13:=edge_ports 11 13 _ _ (actual_edge 11 rows hc 13 (by decide))
      have rec13 : highCarryAt (rows.getD 13 []) (scalarCarry 13) 10=
          ((rows.getD 13 []).getD 10 0+highCarryAt (rows.getD 13 []) (scalarCarry 13) 11)/10 :=
        highCarryAt_eq _ _ 10 (by rw [p13.1]; decide)
      change highCarryAt (rows.getD 13 []) (scalarCarry 13) 10=0 at zero13
      rw [zero13,tail13] at rec13
      omega
  have p12:=edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let w0 := (rows.getD (base+12) []).getD 11 0
  have q12twelve : (rows.getD (base+12) []).take 12=
      source12 k11 j i p.val q.val r.val s.val t.val v.val w0 := by
    have append:=take_succ_getD (rows.getD (base+12) []) 11 (by rw [p12.1]; omega)
    rw [inc.q12] at append
    exact append
  obtain ⟨g,gd,e12⟩:=caps_forward_prefix width rows hc base hb
    12 (by decide) 12 (by decide) hw 11 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 12 := gd
  have q13eleven : (rows.getD (base+13) []).take 11=
      image11 k11 j i p.val q.val r.val s.val t.val v.val w0 g.val := by
    change (rows.getD (base+13) []).take 11=
      (step 12 ((rows.getD (base+12) []).take 12) g.val).take 11 at e12
    simpa only [q12twelve,image11] using e12
  have rec12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=
      (w0+highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 12)/10 :=
    highCarryAt_eq _ _ 11 (by rw [p12.1]; omega)
  have cut11 : f.val=(w0+g.val)/10 := by
    rw [←inc.fcut,←gcut] at rec12
    exact rec12
  have lower:=image11_lower k11 j i p.val q.val r.val s.val t.val v.val w0 g.val f.val
    (Nat.le_of_lt_succ f.isLt) vcase cut11
  refine ⟨hw,?_⟩
  rw [take_value _ _ 11 10 (by decide) q13eleven]
  exact lower

theorem caps_phase13_ninth_ten_tenth_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 11≤width)
    (entry13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,10,11])
    (lower : 7≤(rows.getD (base+13) []).getD 10 0)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0)
    (cut16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=1) :
    False := by
  have p13:=edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let q0 := (rows.getD (base+13) []).getD 10 0
  have q13raw : (rows.getD (base+13) []).take 11=[8,6,6,8,7,10,8,9,10,11,q0] :=
    (take_succ_getD _ 10 (by rw [p13.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [q0]) entry13)
  have qb : q0≤18 := p13.2.2.1 q0 (List.mem_of_mem_take (by rw [q13raw]; simp))
  let q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  have qval : q.val=(rows.getD (base+13) []).getD 10 0 := rfl
  have q13 : (rows.getD (base+13) []).take 11=[8,6,6,8,7,10,8,9,10,11,q.val] := q13raw
  obtain ⟨a,ad,e13⟩:=caps_forward_prefix width rows hc base hb
    13 (by decide) 11 (by decide) hw 11 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11 := ad
  have q14 : (rows.getD (base+14) []).take 11=eleven14 q.val a.val := by
    change (rows.getD (base+14) []).take 11=
      (step 13 ((rows.getD (base+13) []).take 11) a.val).take 11 at e13
    simpa only [q13,eleven14] using e13
  obtain ⟨b,bd,e14⟩:=caps_forward_prefix width rows hc base hb
    14 (by decide) 11 (by decide) hw 11 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 11 := bd
  have q15 : (rows.getD (base+15) []).take 11=eleven15 q.val a.val b.val := by
    change (rows.getD (base+15) []).take 11=
      (step 14 ((rows.getD (base+14) []).take 11) b.val).take 11 at e14
    simpa only [q14,eleven15] using e14
  obtain ⟨c,cd,e15⟩:=caps_forward_prefix width rows hc base hb
    15 (by decide) 11 (by decide) hw 11 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11 := cd
  have q16 : (rows.getD (base+16) []).take 11=eleven16 q.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 11=
      (step 15 ((rows.getD (base+15) []).take 11) c.val).take 11 at e15
    simpa only [q15,eleven16] using e15
  obtain ⟨d,dd,e16⟩:=caps_forward_prefix width rows hc base hb
    16 (by decide) 11 (by decide) hw 10 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11 := dd
  have q17 : (rows.getD (base+17) []).take 10=eleven17 q.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 10=
      (step 16 ((rows.getD (base+16) []).take 11) d.val).take 10 at e16
    simpa only [q16,eleven17] using e16
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10
  have eb : e0≤1 := highCarryAt_le_one _ _ 10 p17.2.2.1 (scalarCarry_le_one _)
  let e : Fin 2 := ⟨e0,Nat.lt_succ_of_le eb⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10 := rfl
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=
      (q.val+highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11)/10 := by
    simpa only [qval] using highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13)) 10 (by rw [p13.1]; omega)
  have gate13 : (q.val+a.val)/10=0 := by
    rw [←acut] at rec13
    exact rec13.symm.trans cut13
  have p15:=edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=
      ((rows.getD (base+15) []).getD 10 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11)/10 :=
    highCarryAt_eq _ _ 10 (by rw [p15.1]; omega)
  have gate15 : ((eleven15 q.val a.val b.val).getD 10 0+c.val)/10=0 := by
    rw [take_value _ _ 11 10 (by decide) q15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have p16:=edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  have rec16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=
      ((rows.getD (base+16) []).getD 10 0+
        highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11)/10 :=
    highCarryAt_eq _ _ 10 (by rw [p16.1]; omega)
  have gate16 : ((eleven16 q.val a.val b.val c.val).getD 10 0+d.val)/10=1 := by
    rw [take_value _ _ 11 10 (by decide) q16,←dcut] at rec16
    exact rec16.symm.trans cut16
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=
      ((rows.getD (base+17) []).getD 9 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10)/10 :=
    highCarryAt_eq _ _ 9 (by rw [p17.1]; omega)
  have gate17 : ((eleven17 q.val a.val b.val c.val d.val).getD 9 0+e.val)/10=1 := by
    rw [take_value _ _ 10 9 (by decide) q17,←ecut] at rec17
    exact rec17.symm.trans cut17
  exact eleventh_impossible q a b c d e
    (by simpa only [qval] using lower) gate13 gate15 gate16 gate17

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_ten_excluded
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
    (ninth13 : (rows.getD (base+13) []).getD 8 0=10) : False := by
  have ports:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25
  have source :
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0 ∧
      (rows.getD (base+17) []).getD 7 0=10 := by
    rcases ports.2.1 with h | h | h | h | h | h <;> omega
  obtain ⟨z17,a17,b18,c19,d20,e21,tail⟩:=
    Terminal13SevenTenThirteenNinthTwelveClosed.caps_low11_phase13_seven_ten_thirteen_eighth_ten_ninth_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 source.2.2
  have later : NinthPort ((rows.getD (base+17) []).getD 8 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9) := by
    simpa only [tail.zval,tail.acut,NinthPort] using tail.selected.1
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,v,f,inc⟩:=
    caps_low11_phase13_seven_ten_thirteen_ninth_ten_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13
  have entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,10] := by
    have y10 : y.val=10 := inc.prior.yval.trans ninth13
    simpa only [y10] using inc.prior.q13_literal
  obtain ⟨z,az,bz,cz,dz,ez,forward⟩:=caps_phase13_ninth_ten_tenth_profile
    width rows hc base hb (Nat.le_trans (by decide) inc.width_eleven)
    entry13 inc.upper13 source.1 source.2.1 later
  rcases forward.selected.1 with low | high
  · have tenth11 : (rows.getD (base+13) []).getD 9 0=11 := forward.zval.symm.trans low.1
    have zero13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0 :=
      forward.acut.symm.trans low.2
    have incoming:=caps_low11_phase13_seven_ten_thirteen_ninth_ten_tenth_eleven_incoming
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13 tenth11 zero13
    have entry13ten : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,10,11] := by
      simpa only [low.1] using forward.q13
    exact caps_phase13_ninth_ten_tenth_eleven_excluded width rows hc base hb
      (Nat.le_trans (by decide) incoming.1) entry13ten incoming.2 zero13
      (forward.ccut.symm.trans forward.selected.2.1)
      (forward.dcut.symm.trans forward.selected.2.2.1)
      (forward.ecut.symm.trans forward.selected.2.2.2.2)
  · exact caps_low11_phase13_seven_ten_thirteen_ninth_ten_tenth_thirteen_high_excluded
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13
      (forward.zval.symm.trans high.1) (forward.acut.symm.trans high.2)

def RemainingCases (y c x e : Nat) : Prop :=
  (y=11 ∧ c=0 ∧ x=14 ∧ e=0) ∨
  (y=13 ∧ c=1 ∧ x=14 ∧ e=0) ∨
  (y=11 ∧ c=1 ∧ x=15 ∧ e=0)

theorem remaining_values (y a c x e : Nat)
    (selected : Terminal13SevenTenThirteenNineHighEarly.SourceCases y a c x e)
    (safe10 : y≠10) (safe12 : y≠12) (upper : y≤13) :
    a=1 ∧ RemainingCases y c x e := by
  rcases selected with h | h | h | h | h | h
  · omega
  · omega
  · exact ⟨h.2.1,Or.inl ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  · exact ⟨h.2.1,Or.inr (Or.inl ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩)⟩
  · exact ⟨h.2.1,Or.inr (Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩)⟩
  · omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenNinthTwelveClosed.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1 ∧
    RemainingCases ((rows.getD (base+13) []).getD 8 0)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)
      ((rows.getD (base+17) []).getD 7 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)

theorem caps_low11_phase13_seven_ten_thirteen_ninth_ten_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenNinthTwelveClosed.caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  have ports:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25
  have safe10 : (rows.getD (base+13) []).getD 8 0≠10 := by
    intro tenth
    exact caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_ten_excluded
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 tenth
  have safe12:=prior.nine_high fifth25 cut25
  have upper:=(prior.prior.nine_high fifth25 cut25).2
  exact remaining_values _ _ _ _ _ ports.2.1 safe10 safe12 upper

theorem caps_low11_phase13_seven_ten_thirteen_ninth_ten_closed_ports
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
    RemainingCases ((rows.getD (base+13) []).getD 8 0)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9)
      ((rows.getD (base+17) []).getD 7 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8) := by
  exact (caps_low11_phase13_seven_ten_thirteen_ninth_ten_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).nine_high fifth25 cut25

#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_ten_incoming_profile
#print axioms caps_phase12_three_nine_high_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_ten_tenth_thirteen_high_excluded
#print axioms caps_phase13_ninth_ten_tenth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_ten_tenth_eleven_incoming
#print axioms caps_phase13_ninth_ten_tenth_eleven_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_ten_excluded
#print axioms remaining_values
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_ten_closed_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_ten_closed_ports
end W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosed
