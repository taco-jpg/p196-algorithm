import P196.W20ScalarT240.Terminal13SevenTenThirteenFiveTenthAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosedActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal13SevenTenThirteenFiveTenth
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

private theorem nonmoving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=0) (ha : advance t≠1)
    (i : Nat) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,↓reduceIte] at hr
  exact ht.symm.trans hr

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


structure FiveEarlyProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenTwentyOneFourClosed.FiveProfile width rows base
  xval : x.val=(rows.getD (base+17) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10
  q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,11,13,17,14,9,x.val]
  q18 : (rows.getD (base+18) []).take 10=Terminal13SevenTenThirteenTwentyOneFourClosed.early18 x.val a.val
  q19 : (rows.getD (base+19) []).take 10=Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x.val a.val b.val
  q20 : (rows.getD (base+20) []).take 10=Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x.val a.val b.val c.val
  q21 : (rows.getD (base+21) []).take 9=Terminal13SevenTenThirteenTwentyOneFourClosed.early21 x.val a.val b.val c.val d.val
  gate17 : (x.val+a.val)/10=0
  gate18 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early18 x.val a.val).getD 9 0+b.val)/10=0
  gate19 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x.val a.val b.val).getD 9 0+c.val)/10=1
  gate20 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x.val a.val b.val c.val).getD 9 0+d.val)/10=1
  selected : FiveCases x.val a.val b.val c.val d.val

theorem caps_phase17_five_target_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal13SevenTenThirteenTwentyOneFourClosed.FiveProfile width rows base) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, FiveEarlyProfile width rows base x a b c d := by
  have hw : 10≤width := by have h:=prior.width_eleven; omega
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let x0:=(rows.getD (base+17) []).getD 9 0
  have q17raw : (rows.getD (base+17) []).take 10=[10,7,6,8,11,13,17,14,9,x0] := by
    calc
      _ = (rows.getD (base+17) []).take 9 ++ [x0] :=
        take_succ_getD _ 9 (by rw [p17.1]; omega)
      _ = [10,7,6,8,11,13,17,14,9] ++ [x0] := by rw [prior.prior.q17]
      _ = _ := rfl
  have xb : x0≤18 := p17.2.2.1 x0 (List.mem_of_mem_take (by rw [q17raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+17) []).getD 9 0 := rfl
  have q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,11,13,17,14,9,x.val] := q17raw
  obtain ⟨a,ad,e17⟩:=caps_forward_prefix width rows hc base hb
    17 (by decide) 10 (by decide) hw 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10 := ad
  have q18 : (rows.getD (base+18) []).take 10=Terminal13SevenTenThirteenTwentyOneFourClosed.early18 x.val a.val := by
    change (rows.getD (base+18) []).take 10=
      (step 17 ((rows.getD (base+17) []).take 10) a.val).take 10 at e17
    simpa only [q17,Terminal13SevenTenThirteenTwentyOneFourClosed.early18] using e17
  obtain ⟨b,bd,e18⟩:=caps_forward_prefix width rows hc base hb
    18 (by decide) 10 (by decide) hw 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10 := bd
  have q19 : (rows.getD (base+19) []).take 10=Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x.val a.val b.val := by
    change (rows.getD (base+19) []).take 10=
      (step 18 ((rows.getD (base+18) []).take 10) b.val).take 10 at e18
    simpa only [q18,Terminal13SevenTenThirteenTwentyOneFourClosed.early19] using e18
  obtain ⟨c,cd,e19⟩:=caps_forward_prefix width rows hc base hb
    19 (by decide) 10 (by decide) hw 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10 := cd
  have q20 : (rows.getD (base+20) []).take 10=Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x.val a.val b.val c.val := by
    change (rows.getD (base+20) []).take 10=
      (step 19 ((rows.getD (base+19) []).take 10) c.val).take 10 at e19
    simpa only [q19,Terminal13SevenTenThirteenTwentyOneFourClosed.early20] using e19
  obtain ⟨d,dd,e20⟩:=caps_forward_prefix width rows hc base hb
    20 (by decide) 10 (by decide) hw 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10 := dd
  have q21 : (rows.getD (base+21) []).take 9=Terminal13SevenTenThirteenTwentyOneFourClosed.early21 x.val a.val b.val c.val d.val := by
    change (rows.getD (base+21) []).take 9=
      (step 20 ((rows.getD (base+20) []).take 10) d.val).take 9 at e20
    simpa only [q20,Terminal13SevenTenThirteenTwentyOneFourClosed.early21] using e20
  have rec17:=highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 9
    (by rw [p17.1]; omega)
  have gate17 : (x.val+a.val)/10=0 := by
    rw [←xval,←acut] at rec17
    exact rec17.symm.trans prior.prior.cut17nine
  have p18:=edge_ports width (base+18) _ _
    (actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide)))
  have rec18:=highCarryAt_eq (rows.getD (base+18) []) (scalarCarry (base+18)) 9
    (by rw [p18.1]; omega)
  have gate18 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early18 x.val a.val).getD 9 0+b.val)/10=0 := by
    rw [take_value _ _ 10 9 (by decide) q18,←bcut] at rec18
    exact rec18.symm.trans prior.prior.cut18nine
  have p19:=edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have rec19:=highCarryAt_eq (rows.getD (base+19) []) (scalarCarry (base+19)) 9
    (by rw [p19.1]; omega)
  have gate19 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early19 x.val a.val b.val).getD 9 0+c.val)/10=1 := by
    rw [take_value _ _ 10 9 (by decide) q19,←ccut] at rec19
    exact rec19.symm.trans prior.prior.cut19nine
  have p20:=edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have rec20:=highCarryAt_eq (rows.getD (base+20) []) (scalarCarry (base+20)) 9
    (by rw [p20.1]; omega)
  have gate20 : ((Terminal13SevenTenThirteenTwentyOneFourClosed.early20 x.val a.val b.val c.val).getD 9 0+d.val)/10=1 := by
    rw [take_value _ _ 10 9 (by decide) q20,←dcut] at rec20
    exact rec20.symm.trans prior.cut20nine
  have lower : 2≤x.val := by simpa only [xval] using prior.tenth17_lower
  have selected:=five_certificate x a b c d lower gate17 gate18 gate19 gate20
  exact ⟨x,a,b,c,d,{
    prior:=prior,xval:=xval,acut:=acut,bcut:=bcut,ccut:=ccut,dcut:=dcut
    q17:=q17,q18:=q18,q19:=q19,q20:=q20,q21:=q21
    gate17:=gate17,gate18:=gate18,gate19:=gate19,gate20:=gate20,selected:=selected }⟩

theorem caps_phase15_eleven_zero_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 11≤width)
    (fifteen : (rows.getD (base+15) []).getD 9 0=11)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0)
    (sixteen : (rows.getD (base+16) []).getD 9 0=3)
    (upper : (rows.getD (base+17) []).getD 9 0≤3) : False := by
  have ht16 : base+16<240 := phase_lt base 16 hb (by decide)
  have ht17 : base+17<240 := phase_lt base 17 hb (by decide)
  have nt15 : (base+15+1)%240=base+16 := by omega
  have nt16 : (base+16+1)%240=base+17 := by omega
  have e15 : edgeB width (base+15) (rows.getD (base+15) []) (rows.getD (base+16) [])=true := by
    simpa only [nt15] using actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide))
  have e16 : edgeB width (base+16) (rows.getD (base+16) []) (rows.getD (base+17) [])=true := by
    simpa only [nt16] using actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide))
  have p15:=edge_ports width (base+15) _ _ e15
  have p16:=edge_ports width (base+16) _ _ e16
  have lb15:=p15.2.2.2.1 9
  have recLow15:=lowCarryAt_succ (rows.getD (base+15) [])
    (leftLow (base+15) (cut (base+15))) 9 (by rw [p15.1]; omega)
  have low15 : lowCarryAt (rows.getD (base+15) [])
      (leftLow (base+15) (cut (base+15))) 10=1 := by
    rw [fifteen] at recLow15
    omega
  have recHigh15:=highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15)) 10
    (by rw [p15.1]; omega)
  have gate15 : ((rows.getD (base+15) []).getD 10 0+
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11)/10=0 :=
    recHigh15.symm.trans cut15
  have clk15 : clock (base+15)=0 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have adv15 : advance (base+15)≠1 := by
    rcases hb with hb | hb | hb <;> subst base <;> decide
  have cell15:=nonmoving_cell width (base+15) _ _ e15 clk15 adv15 10 (by omega)
  rw [lowDigitAt_eq _ _ 10 (by rw [p15.1]; omega),low15,
    highDigitAt_eq _ _ 10 (by rw [p15.1]; omega)] at cell15
  have positive:=zero_high_positive ((rows.getD (base+15) []).getD 10 0)
    (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11) gate15
  have nextPositive : 1≤(rows.getD (base+16) []).getD 10 0 := by omega
  have lb16:=p16.2.2.2.1 9
  have recLow16:=lowCarryAt_succ (rows.getD (base+16) [])
    (leftLow (base+16) (cut (base+16))) 9 (by rw [p16.1]; omega)
  have low16 : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 10=0 := by
    rw [sixteen] at recLow16
    omega
  have cb16:=p16.2.2.2.2.1 10
  have reflected16 : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=
      3+highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := by
    rw [highDigitAt_eq _ _ 9 (by rw [p16.1]; omega),sixteen]
    exact Nat.mod_eq_of_lt (by omega)
  have clk16 : clock (base+16)=1 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have adv16 : advance (base+16)=1 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have cell16:=moving_cell width (base+16) _ _ e16 clk16 adv16 9 (by omega)
  rw [reflected16] at cell16
  have high16zero : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10=0 := by omega
  have lowDigit16zero : lowDigitAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 10=0 := by omega
  have recHigh16:=highCarryAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 10
    (by rw [p16.1]; omega)
  rw [high16zero] at recHigh16
  have vb : (rows.getD (base+16) []).getD 10 0<10 := by omega
  have image16:=lowDigitAt_eq (rows.getD (base+16) [])
    (leftLow (base+16) (cut (base+16))) 10 (by rw [p16.1]; omega)
  rw [low16,Nat.add_zero,Nat.mod_eq_of_lt vb] at image16
  omega

structure IncomingBoundProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k sigma : Fin 2) : Prop where
  prior : ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u : Fin 2,
    Terminal13SevenTenThirteenIncoming.ActualProfile width rows base k j i p q r s t x y b c d a l u
  ninth13 : (rows.getD (base+13) []).getD 8 0=11+2*sigma.val
  tenth12 : (rows.getD (base+12) []).getD 9 0=4+2*sigma.val ∨
    (rows.getD (base+12) []).getD 9 0=13+2*sigma.val
  reflected12 : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9≤5+2*sigma.val
  upper13 : (rows.getD (base+13) []).getD 9 0≤14+2*sigma.val

theorem caps_low11_phase13_matched_incoming_tenth_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (hw : 11≤width) (sigma : Fin 2)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=11+2*sigma.val) :
    IncomingBoundProfile width rows base k11 sigma := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩:=
    Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨oldY,old⟩:=prior.prior.incoming
  have imageValue : (Terminal13SevenTenThirteenIncoming.image9 k11 j i
      p.val q.val r.val s.val t.val l.val).getD 8 0=11+2*sigma.val :=
    (take_value _ _ 9 8 (by decide) prior.q13).symm.trans ninth13
  have selected:=incoming_tenth_select k11 j i sigma
    p.val q.val r.val s.val t.val b.val d.val a.val l.val
    (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ l.isLt) old.prior.pcase old.prior.qcase
    prior.prior.rcase prior.incoming_ninth prior.cut9 imageValue
  have ht13 : base+13<240 := phase_lt base 13 hb (by decide)
  have nt12 : (base+12+1)%240=base+13 := by omega
  have e12 : edgeB width (base+12) (rows.getD (base+12) []) (rows.getD (base+13) [])=true := by
    simpa only [nt12] using actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide))
  have p12:=edge_ports width (base+12) _ _ e12
  have reflected : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9≤5+2*sigma.val := by
    rw [highDigitAt_eq _ _ 9 (by rw [p12.1]; omega),←prior.tval,←prior.lcut]
    exact reflected_upper sigma t.val l.val (Nat.le_of_lt_succ l.isLt) selected
  have lowBound : lowDigitAt (rows.getD (base+12) [])
      (leftLow (base+12) (cut (base+12))) 10≤9 := by
    rw [lowDigitAt_eq _ _ 10 (by rw [p12.1]; omega)]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have clk12 : clock (base+12)=1 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have adv12 : advance (base+12)=1 := by
    rcases hb with hb | hb | hb <;> subst base <;> rfl
  have cell12:=moving_cell width (base+12) _ _ e12 clk12 adv12 9 (by omega)
  have upper13 : (rows.getD (base+13) []).getD 9 0≤14+2*sigma.val := by omega
  have physical : (rows.getD (base+12) []).getD 9 0=4+2*sigma.val ∨
      (rows.getD (base+12) []).getD 9 0=13+2*sigma.val := by
    simpa only [prior.tval] using selected
  exact {
    prior:=⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩
    ninth13:=ninth13,tenth12:=physical,reflected12:=reflected,upper13:=upper13 }

structure MatchedProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenTwentyOneFourClosed.FiveProfile width rows base
  future : ∃ x : Fin 19, ∃ a b c d : Fin 2, FiveEarlyProfile width rows base x a b c d
  source : ∃ i : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
    Terminal13SevenTenThirteenFourteenNinth.SourceProfile rows base i z a b c d ∧
    IncomingBoundProfile width rows base k11 i ∧
    SourceCases i.val z.val a.val c.val
      ((rows.getD (base+15) []).getD 9 0) ((rows.getD (base+16) []).getD 9 0) ∧
    z.val=10+3*i.val ∧ a.val=1 ∧ c.val=1 ∧
    (rows.getD (base+15) []).getD 9 0=5+10*i.val ∧
    (rows.getD (base+16) []).getD 9 0=12
  tenth17 : (rows.getD (base+17) []).getD 9 0=2 ∨
    (rows.getD (base+17) []).getD 9 0=3
  tenth16 : (rows.getD (base+16) []).getD 9 0=12
  cut13ten : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1
  cut15ten : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1
  selected : ((rows.getD (base+13) []).getD 8 0=11 ∧
      (rows.getD (base+13) []).getD 9 0=10) ∨
    ((rows.getD (base+13) []).getD 8 0=13 ∧
      (rows.getD (base+13) []).getD 9 0=13)

theorem caps_low11_phase13_small_matched_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (old : Terminal13SevenTenThirteenTwentyOneFourClosed.FiveProfile width rows base)
    (small : (rows.getD (base+17) []).getD 9 0=2 ∨
      (rows.getD (base+17) []).getD 9 0=3) :
    MatchedProfile width rows base k11 := by
  obtain ⟨x,A,B,C,D,early⟩:=caps_phase17_five_target_tenth_profile width rows hc base hb old
  have tenth17 : (rows.getD (base+17) []).getD 9 0=2 ∨
      (rows.getD (base+17) []).getD 9 0=3 := small
  have upper17 : (rows.getD (base+17) []).getD 9 0≤3 := by omega
  obtain ⟨i,z,a,b,c,d,source⟩:=old.prior.source
  have target : (Terminal13SevenTenThirteenFourteenNinth.source17 i.val z.val a.val b.val c.val d.val).getD 8 0=9 :=
    (take_value _ _ 9 8 (by decide) source.q17).symm.trans old.prior.ninth17
  have selection : SourceCases i.val z.val a.val c.val
      ((rows.getD (base+15) []).getD 9 0) ((rows.getD (base+16) []).getD 9 0) := by
    rw [take_value _ _ 10 9 (by decide) source.q15,
      take_value _ _ 10 9 (by decide) source.q16]
    exact source_certificate i z a b c d source.gate13 source.gate15 target
  have ninth13 : (rows.getD (base+13) []).getD 8 0=11+2*i.val :=
    take_value _ _ 10 8 (by decide) source.q13
  have incoming:=caps_low11_phase13_matched_incoming_tenth_bound
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 old.width_eleven i ninth13
  have safe : (rows.getD (base+16) []).getD 9 0≠3 := by
    intro bad
    rcases selection with h | h | h
    · omega
    · exact caps_phase15_eleven_zero_three_excluded width rows hc base hb old.width_eleven
        h.2.2.2.1 (source.ccut.symm.trans h.2.2.1) bad upper17
    · omega
  have upper13 : z.val≤14+2*i.val := by simpa only [source.zval] using incoming.upper13
  have refined:=source_refined i.val z.val a.val c.val
    ((rows.getD (base+15) []).getD 9 0) ((rows.getD (base+16) []).getD 9 0)
    selection safe upper13
  have tenth13 : (rows.getD (base+13) []).getD 9 0=10+3*i.val :=
    source.zval.symm.trans refined.1
  have selected : ((rows.getD (base+13) []).getD 8 0=11 ∧
        (rows.getD (base+13) []).getD 9 0=10) ∨
      ((rows.getD (base+13) []).getD 8 0=13 ∧
        (rows.getD (base+13) []).getD 9 0=13) := by
    have ib:=i.isLt
    have ii : i.val=0 ∨ i.val=1 := by omega
    rcases ii with hi | hi
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  exact {
    prior:=old,future:=⟨x,A,B,C,D,early⟩
    source:=⟨i,z,a,b,c,d,source,incoming,selection,
      refined.1,refined.2.1,refined.2.2.1,refined.2.2.2.1,refined.2.2.2.2⟩
    tenth17:=tenth17,tenth16:=refined.2.2.2.2
    cut13ten:=source.acut.symm.trans refined.2.1
    cut15ten:=source.ccut.symm.trans refined.2.2.1,selected:=selected }


theorem caps_phase20_tenth_high_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (eighth19 : (rows.getD (base+19) []).getD 7 0=6)
    (ninth19 : (rows.getD (base+19) []).getD 8 0=9)
    (eighth20 : (rows.getD (base+20) []).getD 7 0=14)
    (ninth20 : (rows.getD (base+20) []).getD 8 0=9)
    (tenth19 : (rows.getD (base+19) []).getD 9 0=9)
    (tenth20 : (rows.getD (base+20) []).getD 9 0=9)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1)
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=1) : False := by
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
  have low19ten : lowCarryAt (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 10=0 := by
    have rec:=lowCarryAt_succ (rows.getD (base+19) []) (leftLow (base+19) (cut (base+19))) 9 (by rw [p19.1]; omega)
    rw [tenth19,low19nine] at rec
    exact rec
  have low20ten : lowCarryAt (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 10=1 := by
    have rec:=lowCarryAt_succ (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 9 (by rw [p20.1]; omega)
    rw [tenth20,low20nine] at rec
    exact rec
  have previous : highDigitAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=0 := by
    rw [highDigitAt_eq _ _ 9 (by rw [p20.1]; omega),tenth20,cut20]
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
  have source_low : lowCarryAt (rows.getD (base+19) []) (leftLow ((base+20)-1) (cut ((base+20)-1))) 10=0 := by
    simpa only [pred] using low19ten
  have source_high : highCarryAt (rows.getD (base+19) []) (scalarCarry ((base+20)-1)) 10=1 := by
    simpa only [pred] using cut19
  have target : highCarryAt (rows.getD (base+21) []) (scalarCarry ((base+20+1)%240)) (10-1)=1 := by
    simpa only [next20] using cut21
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edge19 edge20 clock19 advance19 clock20 advance20
    10 (by decide) hw source_low source_high low20ten cut20 target previous

structure ExceptionalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : FiveEarlyProfile width rows base x a b c d
  selected : (x.val=4 ∨ x.val=9) ∧ a.val=0 ∧ b.val=0 ∧ c.val=1 ∧ d.val=1
  tenth19 : (rows.getD (base+19) []).getD 9 0=9
  tenth20 : (rows.getD (base+20) []).getD 9 0=9
  ninth21 : (rows.getD (base+21) []).getD 8 0=0
  cut21nine : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0

theorem caps_phase17_five_exceptional_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d : Fin 2)
    (prior : FiveEarlyProfile width rows base x a b c d)
    (selected : (x.val=4 ∨ x.val=9) ∧ a.val=0 ∧ b.val=0 ∧ c.val=1 ∧ d.val=1) :
    ExceptionalProfile width rows base x a b c d := by
  have values:=exceptional_values x.val a.val b.val c.val d.val selected
  have tenth19 : (rows.getD (base+19) []).getD 9 0=9 :=
    (take_value _ _ 10 9 (by decide) prior.q19).trans values.1
  have tenth20 : (rows.getD (base+20) []).getD 9 0=9 :=
    (take_value _ _ 10 9 (by decide) prior.q20).trans values.2.1
  have ninth21 : (rows.getD (base+21) []).getD 8 0=0 :=
    (take_value _ _ 9 8 (by decide) prior.q21).trans values.2.2
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have bound:=p21.2.2.2.2.1 9
  have cut21nine : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0 := by
    by_cases zero : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0
    · exact zero
    · have one : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=1 := by omega
      exact False.elim (caps_phase20_tenth_high_dead_excluded width rows hc base hb
        (by have h:=prior.prior.width_eleven; omega)
        prior.prior.prior.eighth19 prior.prior.prior.ninth19
        prior.prior.prior.eighth20 prior.prior.prior.ninth20 tenth19 tenth20
        (prior.ccut.symm.trans selected.2.2.2.1)
        (prior.dcut.symm.trans selected.2.2.2.2) one)
  exact {
    prior:=prior,selected:=selected,tenth19:=tenth19,tenth20:=tenth20
    ninth21:=ninth21,cut21nine:=cut21nine }

structure FiveProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenTwentyOneFourClosed.FiveProfile width rows base
  early : ∃ x : Fin 19, ∃ a b c d : Fin 2, FiveEarlyProfile width rows base x a b c d
  selected : (rows.getD (base+17) []).getD 9 0=2 ∨
    (rows.getD (base+17) []).getD 9 0=3 ∨
    (rows.getD (base+17) []).getD 9 0=4 ∨
    (rows.getD (base+17) []).getD 9 0=9
  small : ((rows.getD (base+17) []).getD 9 0=2 ∨
    (rows.getD (base+17) []).getD 9 0=3) → MatchedProfile width rows base k11
  exceptional : ((rows.getD (base+17) []).getD 9 0=4 ∨
    (rows.getD (base+17) []).getD 9 0=9) →
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ExceptionalProfile width rows base x a b c d

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenTwentyOneFourClosed.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    FiveProfile width rows base k11

theorem caps_low11_phase13_seven_ten_thirteen_five_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenTwentyOneFourClosed.caps_low11_phase13_seven_ten_thirteen_twenty_one_four_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior,nine_high:=?_ }
  intro fifth25 cut25
  have old:=prior.nine_high fifth25 cut25
  obtain ⟨x,a,b,c,d,early⟩:=caps_phase17_five_target_tenth_profile width rows hc base hb old
  have selected : (rows.getD (base+17) []).getD 9 0=2 ∨
      (rows.getD (base+17) []).getD 9 0=3 ∨
      (rows.getD (base+17) []).getD 9 0=4 ∨
      (rows.getD (base+17) []).getD 9 0=9 := by
    have h:=early.selected
    unfold FiveCases at h
    rw [early.xval] at h
    omega
  refine {
    prior:=old,early:=⟨x,a,b,c,d,early⟩,selected:=selected
    small:=?_,exceptional:=?_ }
  · intro small
    exact caps_low11_phase13_small_matched_tenth_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 old small
  · intro large
    have selected : (x.val=4 ∨ x.val=9) ∧ a.val=0 ∧ b.val=0 ∧ c.val=1 ∧ d.val=1 := by
      rcases early.selected with small | largePorts
      · rw [early.xval] at small
        omega
      · exact largePorts
    exact ⟨x,a,b,c,d,caps_phase17_five_exceptional_profile
      width rows hc base hb x a b c d early selected⟩

theorem caps_low11_phase13_seven_ten_thirteen_five_tenth_ports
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
    11≤width ∧
    ((rows.getD (base+17) []).getD 9 0=2 ∨
      (rows.getD (base+17) []).getD 9 0=3 ∨
      (rows.getD (base+17) []).getD 9 0=4 ∨
      (rows.getD (base+17) []).getD 9 0=9) ∧
    (((rows.getD (base+17) []).getD 9 0=4 ∨
      (rows.getD (base+17) []).getD 9 0=9) →
      (rows.getD (base+19) []).getD 9 0=9 ∧
      (rows.getD (base+20) []).getD 9 0=9 ∧
      (rows.getD (base+21) []).getD 8 0=0 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0) := by
  have p:=(caps_low11_phase13_seven_ten_thirteen_five_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).nine_high fifth25 cut25
  refine ⟨p.prior.width_eleven,p.selected,?_⟩
  intro large
  obtain ⟨x,a,b,c,d,old⟩:=p.exceptional large
  exact ⟨old.tenth19,old.tenth20,old.ninth21,old.cut21nine⟩

#print axioms caps_phase17_five_target_tenth_profile
#print axioms caps_phase15_eleven_zero_three_excluded
#print axioms caps_low11_phase13_matched_incoming_tenth_bound
#print axioms caps_low11_phase13_small_matched_tenth_profile
#print axioms caps_phase20_tenth_high_dead_excluded
#print axioms caps_phase17_five_exceptional_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_five_tenth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_five_tenth_ports
end W20ScalarT240.Terminal13SevenTenThirteenFiveTenth
