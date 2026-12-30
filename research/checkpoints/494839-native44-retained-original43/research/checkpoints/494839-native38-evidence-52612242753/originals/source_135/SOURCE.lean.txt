import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenIncomingActual
import P196.W20ScalarT240.Terminal13SevenTenThirteenNineHighEarlyActual

namespace W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosed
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


private theorem width_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (t : Fin 19) (tval : t.val=(rows.getD (base+12) []).getD 9 0)
    (tt : t.val=7 ∨ t.val=16) : 11≤width := by
  by_cases next : 11≤width
  · exact next
  · have eq10 : width=10 := by omega
    subst width
    have tail12:=caps_scalar_tail 10 rows hc (base+12) (phase_lt base 12 hb (by decide))
    change (rows.getD (base+12) []).getD 9 0=scalar (base+12) at tail12
    exact False.elim (physical_ten base t.val hb tt (tval.trans tail12))

theorem caps_low11_phase13_seven_ten_thirteen_ninth_fourteen_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=14) :
    11≤width ∧ 6≤(rows.getD (base+13) []).getD 9 0 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,prior⟩:=
    Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨oldY,old⟩:=prior.prior.incoming
  have image_value :
      (Terminal13SevenTenThirteenIncoming.image9 k11 j i
        p.val q.val r.val s.val t.val l.val).getD 8 0=14 :=
    (take_value _ _ 9 8 (by decide) prior.q13).symm.trans ninth13
  have selected := incoming_tenth_select k11 j i
    p.val q.val r.val s.val t.val b.val d.val a.val l.val
    (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ l.isLt) old.prior.pcase old.prior.qcase
    prior.prior.rcase prior.incoming_ninth prior.cut9 image_value
  have hw:=width_eleven width rows hc base hb prior.prior.width_ten t prior.tval selected
  have p12:=edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let v0 := (rows.getD (base+12) []).getD 10 0
  have q12eleven : (rows.getD (base+12) []).take 11=
      source11 k11 j i p.val q.val r.val s.val t.val v0 := by
    have append := take_succ_getD (rows.getD (base+12) []) 10 (by rw [p12.1]; omega)
    rw [prior.q12] at append
    exact append
  obtain ⟨e,ed,e12⟩:=caps_forward_prefix width rows hc base hb
    12 (by decide) 11 (by decide) hw 10 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 := ed
  have q13ten : (rows.getD (base+13) []).take 10=
      image10 k11 j i p.val q.val r.val s.val t.val v0 e.val := by
    change (rows.getD (base+13) []).take 10=
      (step 12 ((rows.getD (base+12) []).take 11) e.val).take 10 at e12
    simpa only [q12eleven,image10] using e12
  have rec12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=
      (v0+highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11)/10 := by
    exact highCarryAt_eq _ _ 10 (by rw [p12.1]; omega)
  have cut10 : l.val=(v0+e.val)/10 := by
    rw [←prior.lcut,←ecut] at rec12
    exact rec12
  have lower:=image10_lower k11 j i p.val q.val r.val s.val t.val v0 e.val l.val
    (Nat.le_of_lt_succ l.isLt) selected cut10
  refine ⟨hw,?_⟩
  rw [take_value _ _ 10 9 (by decide) q13ten]
  exact lower

theorem caps_phase13_ninth_fourteen_zero_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,14])
    (lower : 6≤(rows.getD (base+13) []).getD 9 0)
    (cut13nine : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=0)
    (cut15nine : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0) :
    False := by
  have p13:=edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let z0 := (rows.getD (base+13) []).getD 9 0
  have q13raw : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,14,z0] :=
    (take_succ_getD _ 9 (by rw [p13.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry13)
  have zb : z0≤18 := p13.2.2.1 z0 (List.mem_of_mem_take (by rw [q13raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,10,8,9,14,z.val] := q13raw
  obtain ⟨a,ad,e13⟩:=caps_forward_prefix width rows hc base hb
    13 (by decide) 10 (by decide) hw 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 := ad
  have q14 : (rows.getD (base+14) []).take 10=tenth14 z.val a.val := by
    change (rows.getD (base+14) []).take 10=
      (step 13 ((rows.getD (base+13) []).take 10) a.val).take 10 at e13
    simpa only [q13,tenth14] using e13
  obtain ⟨b,bd,e14⟩:=caps_forward_prefix width rows hc base hb
    14 (by decide) 10 (by decide) hw 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 := bd
  have q15 : (rows.getD (base+15) []).take 10=tenth15 z.val a.val b.val := by
    change (rows.getD (base+15) []).take 10=
      (step 14 ((rows.getD (base+14) []).take 10) b.val).take 10 at e14
    simpa only [q14,tenth15] using e14
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=
      (z.val+highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10)/10 := by
    simpa only [zval] using highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13)) 9 (by rw [p13.1]; omega)
  have gate13 : (z.val+a.val)/10=0 := by
    rw [←acut] at rec13
    exact rec13.symm.trans cut13nine
  have zlower : 6≤z.val := by simpa only [zval] using lower
  have outgoing:=tenth15_lower z a b zlower gate13
  have p15:=edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=
      ((rows.getD (base+15) []).getD 9 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10)/10 :=
    highCarryAt_eq _ _ 9 (by rw [p15.1]; omega)
  rw [cut15nine,take_value _ _ 10 9 (by decide) q15] at rec15
  omega

theorem caps_low11_phase13_seven_ten_thirteen_ninth_fourteen_low_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (ninth13 : (rows.getD (base+13) []).getD 8 0=14)
    (cut13nine : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=0)
    (cut15nine : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0) :
    False := by
  have incoming:=caps_low11_phase13_seven_ten_thirteen_ninth_fourteen_incoming
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 ninth13
  have row13:=Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_rows
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have entry13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,10,8,9,14] := by
    simpa only [ninth13] using row13.1
  exact caps_phase13_ninth_fourteen_zero_cuts_excluded width rows hc base hb
    (Nat.le_trans (by decide) incoming.1) entry13 incoming.2 cut13nine cut15nine

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenNineHighEarly.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1 ∧
      (rows.getD (base+13) []).getD 8 0≤13

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  have high:=prior.nine_high fifth25 cut25
  obtain ⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩:=high.joint
  have safe : y.val≠14 := by
    intro hy
    have zeros : ay.val=0 ∧ cy.val=0 := by
      rcases selected with selected | selected | selected | selected | selected | selected <;> omega
    exact caps_low11_phase13_seven_ten_thirteen_ninth_fourteen_low_cuts_excluded
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
      (early.yval.symm.trans hy) (early.acut.symm.trans zeros.1)
      (early.ccut.symm.trans zeros.2)
  have refined:=refined_values y.val ay.val cy.val x.val a.val selected safe
  refine ⟨early.acut.symm.trans refined.1,?_⟩
  simpa only [early.yval] using refined.2

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_refined_ports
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
      (rows.getD (base+13) []).getD 8 0≤13 := by
  exact (caps_low11_phase13_seven_ten_thirteen_nine_high_refined_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).nine_high fifth25 cut25

#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_fourteen_incoming
#print axioms caps_phase13_ninth_fourteen_zero_cuts_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_ninth_fourteen_low_cuts_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_refined_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_refined_ports
end W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosed
