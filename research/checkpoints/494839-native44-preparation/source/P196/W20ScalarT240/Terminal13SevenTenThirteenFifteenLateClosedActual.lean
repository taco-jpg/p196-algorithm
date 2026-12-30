import P196.W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosedAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosedActual

namespace W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosed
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
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,15,z.val]
  q18 : (rows.getD (base+18) []).take 9=ninth18 z.val a.val
  q19 : (rows.getD (base+19) []).take 9=ninth19 z.val a.val b.val
  q20 : (rows.getD (base+20) []).take 9=ninth20 z.val a.val b.val c.val
  q21 : (rows.getD (base+21) []).take 8=ninth21 z.val a.val b.val c.val d.val
  gate17 : (z.val+a.val)/10=0
  gate19 : ((ninth19 z.val a.val b.val).getD 8 0+c.val)/10=0
  gate20 : ((ninth20 z.val a.val b.val c.val).getD 8 0+d.val)/10=1
  gate21 : ((ninth21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1
  selected : NinthCases z.val a.val c.val
    ((ninth21 z.val a.val b.val c.val d.val).getD 7 0) e.val

theorem caps_phase17_eighth_fifteen_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (entry17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,15])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=0)
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=1) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, NinthProfile rows base z a b c d e := by
  have p17:=edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let z0 := (rows.getD (base+17) []).getD 8 0
  have q17raw : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,15,z0] :=
    (take_succ_getD _ 8 (by rw [p17.1]; omega)).trans
      (congrArg (fun q : List Nat => q ++ [z0]) entry17)
  have zb : z0≤18 := p17.2.2.1 z0 (List.mem_of_mem_take (by rw [q17raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+17) []).getD 8 0 := rfl
  have q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,11,13,17,15,z.val] := q17raw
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
  have gate17 : (z.val+a.val)/10=0 := by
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

theorem caps_low11_phase13_seven_ten_thirteen_eighth_fifteen_ninth_profile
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
    (eighth17 : (rows.getD (base+17) []).getD 7 0=15) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, NinthProfile rows base z a b c d e := by
  have prior:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have high:=prior.nine_high fifth25 cut25
  obtain ⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩:=high.joint
  have x15 : x.val=15 := forward.xval.trans eighth17
  have ports : a.val=0 ∧ c.val=0 ∧ d.val=1 ∧ e.val=1 := by
    rcases forward.selected with h | h | h <;> omega
  have entry17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,15] := by
    simpa only [x15] using forward.q17
  exact caps_phase17_eighth_fifteen_ninth_profile width rows hc base hb
    (Nat.le_trans (by decide) prior.prior.prior.prior.prior.prior.width_ten)
    entry17 (forward.acut.symm.trans ports.1)
    (forward.ccut.symm.trans ports.2.1) (forward.dcut.symm.trans ports.2.2.1)
    (forward.ecut.symm.trans ports.2.2.2)

theorem caps_phase21_two_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (entry21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,2,9])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0) : False := by
  obtain ⟨a,ad,e21⟩:=caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) hw 8 (by decide)
  have a1 : a.val=1:=ad.trans cut21
  have q22 : (rows.getD (base+22) []).take 8=obstruction22 := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) a.val).take 8 at e21
    simpa only [entry21,a1,obstruction22] using e21
  obtain ⟨b,bd,e22⟩:=caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) hw 8 (by decide)
  have q23 : (rows.getD (base+23) []).take 8=(step 22 obstruction22 b.val).take 8 := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) b.val).take 8 at e22
    simpa only [q22] using e22
  have lower : 14≤(rows.getD (base+23) []).getD 7 0 := by
    rw [take_value _ _ 8 7 (by decide) q23]
    exact obstruction23_lower b
  have p23:=edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have rec23:=highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 7
    (by rw [p23.1]; omega)
  rw [cut23] at rec23
  omega

theorem caps_low11_phase13_seven_ten_thirteen_eighth_ten_or_fifteen_excluded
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
    (eighth17 : (rows.getD (base+17) []).getD 7 0=10 ∨
      (rows.getD (base+17) []).getD 7 0=15) : False := by
  have prior:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have high:=prior.nine_high fifth25 cut25
  obtain ⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩:=high.joint
  have xcase : x.val=10 ∨ x.val=15 := by
    simpa only [forward.xval] using eighth17
  have t2 : t.val=2 := by
    rcases forward.selected with h | h | h <;> omega
  have g0 : g.val=0 := by
    rcases late.selected with h | h | h | h <;> omega
  have late_ports : (rows.getD (base+21) []).getD 7 0=9 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1 := by
    rcases eighth17 with ten | fifteen
    · obtain ⟨z,az,bz,cz,dz,ez,profile⟩:=
        Terminal13SevenTenThirteenNinthTwelveClosed.caps_low11_phase13_seven_ten_thirteen_eighth_ten_ninth_profile
          width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 ten
      exact ⟨(take_value _ _ 8 7 (by decide) profile.q21).trans profile.selected.2.2.1,
        profile.ecut.symm.trans profile.selected.2.2.2⟩
    · obtain ⟨z,az,bz,cz,dz,ez,profile⟩:=
        caps_low11_phase13_seven_ten_thirteen_eighth_fifteen_ninth_profile
          width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 fifteen
      exact ⟨(take_value _ _ 8 7 (by decide) profile.q21).trans profile.selected.2.2.1,
        profile.ecut.symm.trans profile.selected.2.2.2⟩
  have entry21seven : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,2] := by
    simpa only [t2] using late.q21
  have p21:=edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have hw10:=prior.prior.prior.prior.prior.prior.width_ten
  have entry21 : (rows.getD (base+21) []).take 8=[9,5,13,7,8,6,2,9] := by
    have append:=take_succ_getD (rows.getD (base+21) []) 7 (by rw [p21.1]; omega)
    simpa only [entry21seven,late_ports.1] using append
  exact caps_phase21_two_nine_high_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw10) entry21 late_ports.2 (late.ccut.symm.trans g0)

theorem caps_low11_phase13_seven_ten_thirteen_eighth_fifteen_excluded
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
    (eighth17 : (rows.getD (base+17) []).getD 7 0=15) : False := by
  exact caps_low11_phase13_seven_ten_thirteen_eighth_ten_or_fifteen_excluded
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 (Or.inr eighth17)

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  early : Terminal13SevenTenThirteenNineHighEarly.NineHighProfile rows base
  cut13_nine : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=1
  eighth17 : (rows.getD (base+17) []).getD 7 0=14
  cut17_eight : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0
  cut18_eight : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0
  cut19_eight : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=1
  seventh21 : (rows.getD (base+21) []).getD 6 0=7
  cut21_seven : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0
  q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,14]
  q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,7]
  source13 : ((rows.getD (base+13) []).getD 8 0=11 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0) ∨
    ((rows.getD (base+13) []).getD 8 0=13 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=1)

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenNinthTenClosed.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    RefinedProfile rows base

theorem caps_low11_phase13_seven_ten_thirteen_fifteen_late_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal13SevenTenThirteenNinthTenClosed.caps_low11_phase13_seven_ten_thirteen_ninth_ten_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  have ports:=Terminal13SevenTenThirteenNineHighEarly.caps_low11_phase13_seven_ten_thirteen_nine_high_early_ports
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25
  have safe10 : (rows.getD (base+17) []).getD 7 0≠10 := by
    intro h
    exact caps_low11_phase13_seven_ten_thirteen_eighth_ten_or_fifteen_excluded
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 (Or.inl h)
  have safe15 : (rows.getD (base+17) []).getD 7 0≠15 := by
    intro h
    exact caps_low11_phase13_seven_ten_thirteen_eighth_fifteen_excluded
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 fifth25 cut25 h
  have source:=source_remaining _ _ _ _ _ ports.2.1 safe10 safe15
  have late_ports :
      highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=1 ∧
      (rows.getD (base+21) []).getD 6 0=7 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0 := by
    have fixed:=source.2.1
    rcases ports.2.2 with h | h | h <;> omega
  have earlyprior : Terminal13SevenTenThirteenNineHighEarly.OriginalProfile width rows base k11 :=
    prior.prior.prior.prior
  have high:=earlyprior.nine_high fifth25 cut25
  obtain ⟨y,ay,byy,cy,dy,ey,early,t,e,f,g,h,late,x,a,b,c,d,forward,selected⟩:=high.joint
  have x14 : x.val=14:=forward.xval.trans source.2.1
  have t7 : t.val=7:=forward.tval.trans late_ports.2.2.1
  have q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,14] := by
    simpa only [x14] using forward.q17
  have q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,6,7] := by
    simpa only [t7] using late.q21
  exact {
    early:=high, cut13_nine:=source.1, eighth17:=source.2.1
    cut17_eight:=source.2.2.1, cut18_eight:=late_ports.1, cut19_eight:=late_ports.2.1
    seventh21:=late_ports.2.2.1, cut21_seven:=late_ports.2.2.2
    q17:=q17, q21:=q21, source13:=source.2.2.2 }

theorem caps_low11_phase13_seven_ten_thirteen_fifteen_late_closed_ports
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
    (rows.getD (base+17) []).getD 7 0=14 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 ∧
    highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=1 ∧
    (rows.getD (base+21) []).getD 6 0=7 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=0 ∧
    (((rows.getD (base+13) []).getD 8 0=11 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0) ∨
     ((rows.getD (base+13) []).getD 8 0=13 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=1)) := by
  have profile:=(caps_low11_phase13_seven_ten_thirteen_fifteen_late_closed_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17).nine_high fifth25 cut25
  exact ⟨profile.cut13_nine,profile.eighth17,profile.cut17_eight,profile.cut18_eight,
    profile.cut19_eight,profile.seventh21,profile.cut21_seven,profile.source13⟩

#print axioms caps_phase17_eighth_fifteen_ninth_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_eighth_fifteen_ninth_profile
#print axioms caps_phase21_two_nine_high_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_eighth_ten_or_fifteen_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_eighth_fifteen_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_fifteen_late_closed_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_fifteen_late_closed_ports
end W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosed
