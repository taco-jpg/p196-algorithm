import P196.W20ScalarT240.Terminal13NineReturnTwoAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenNineTenthActual

namespace W20ScalarT240.Terminal13NineReturnTwo
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤25) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem row_length (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).length=width :=
  (edge_ports width t _ _ (actual_edge width rows hc t ht)).1

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem quotient_at (q p : List Nat) (s n a : Nat)
    (hn : n<q.length) (hq : q.take (n+1)=p)
    (ha : highCarryAt q s (n+1)=a) :
    highCarryAt q s n=(p.getD n 0+a)/10 := by
  have value := take_value q p (n+1) n (by omega) hq
  have recurrence : highCarryAt q s n=(q.getD n 0+highCarryAt q s (n+1))/10 :=
    highCarryAt_eq q s n hn
  rw [value,ha] at recurrence
  exact recurrence

private theorem prior_q17 (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (p : Terminal13SevenElevenNineTenth.ActualProfile rows base k11) :
    (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,11,7] := by
  obtain ⟨a,b,c,d,e,ac,bc,cc,dc,ec,az,bz,co,cut16,cut17,q13,q14,q15,q16,q17⟩ := p.2
  exact q17

structure EarlyProfile (rows : List (List Nat)) (base : Nat)
    (k11 a b c d h : Fin 2) : Prop where
  prior : Terminal13SevenElevenNineTenth.ActualProfile rows base k11
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9
  hcut : h.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,11,7]
  q18 : (rows.getD (base+18) []).take 9=row18 a
  q19 : (rows.getD (base+19) []).take 9=row19 a b
  q20 : (rows.getD (base+20) []).take 9=row20 a b c
  q21 : (rows.getD (base+21) []).take 8=row21 a b c d
  q21seven : (rows.getD (base+21) []).take 7=[9,5,13,8,14,16,10+(mode a c).val]
  cut19eight : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=(mode a c).val
  cut21seven : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=1-(mode a c).val
  cut21six : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1

theorem caps_low11_phase13_seven_eleven_nine_early_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ ∃ a b c d h : Fin 2, EarlyProfile rows base k11 a b c d h := by
  obtain ⟨hw,prior⟩ := Terminal13SevenElevenNineTenth.caps_low11_phase13_seven_eleven_nine_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have q17 := prior_q17 rows base k11 prior
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 9 (by decide) (Nat.le_trans (by decide) hw) 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := aa
  have q18 : (rows.getD (base+18) []).take 9=row18 a := by
    change (rows.getD (base+18) []).take 9=
      (step 17 ((rows.getD (base+17) []).take 9) a.val).take 9 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 9 (by decide) (Nat.le_trans (by decide) hw) 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9 := ba
  have q19 : (rows.getD (base+19) []).take 9=row19 a b := by
    change (rows.getD (base+19) []).take 9=
      (step 18 ((rows.getD (base+18) []).take 9) b.val).take 9 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 9 (by decide) (Nat.le_trans (by decide) hw) 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9 := ca
  have q20 : (rows.getD (base+20) []).take 9=row20 a b c := by
    change (rows.getD (base+20) []).take 9=
      (step 19 ((rows.getD (base+19) []).take 9) c.val).take 9 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 9 (by decide) (Nat.le_trans (by decide) hw) 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9 := da
  have q21 : (rows.getD (base+21) []).take 8=row21 a b c d := by
    change (rows.getD (base+21) []).take 8=
      (step 20 ((rows.getD (base+20) []).take 9) d.val).take 8 at e20
    simpa only [q20,row21] using e20
  obtain ⟨v18,v19,v20,v21⟩ := early_rows a b c d
  have q19fixed : (rows.getD (base+19) []).take 9=[6,7,9,11,12,8,13,11,8+a.val] :=
    q19.trans v19
  have q21fixed : (rows.getD (base+21) []).take 8=
      [9,5,13,8,14,16,10+(mode a c).val,eighth21 a c d] := q21.trans v21
  have cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=(mode a c).val := by
    have rr := quotient_at _ _ (scalarCarry (base+19)) 8 c.val
      (by rw [row_length width rows hc (base+19) (phase_lt base 19 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 8<11) hw)
      q19fixed ccut.symm
    change highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=
      (8+a.val+c.val)/10 at rr
    exact rr.trans (mode_cut a c)
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let h : Fin 2 := ⟨highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8,
    Nat.lt_succ_of_le (ports21.2.2.2.2.1 8)⟩
  have hcut21 : h.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8 := rfl
  have cut21seven : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=
      1-(mode a c).val := by
    have rr := quotient_at _ _ (scalarCarry (base+21)) 7 h.val
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 7<11) hw) q21fixed hcut21.symm
    change highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=
      (eighth21 a c d+h.val)/10 at rr
    exact rr.trans (eighth_cut a c d h)
  have q21seven : (rows.getD (base+21) []).take 7=
      [9,5,13,8,14,16,10+(mode a c).val] := by
    have crop := congrArg (List.take 7) q21fixed
    simpa only [List.take_take] using crop
  have cut21six : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 := by
    have rr := quotient_at _ _ (scalarCarry (base+21)) 6 (1-(mode a c).val)
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 6<11) hw) q21seven cut21seven
    change highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=
      (10+(mode a c).val+(1-(mode a c).val))/10 at rr
    exact rr.trans (seventh_cut (mode a c))
  exact ⟨hw,a,b,c,d,h,{
    prior := prior
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    hcut := hcut21
    q17 := q17
    q18 := q18
    q19 := q19
    q20 := q20
    q21 := q21
    q21seven := q21seven
    cut19eight := cut19
    cut21seven := cut21seven
    cut21six := cut21six }⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (k11 a b c d j e f g h : Fin 2) : Prop where
  early : EarlyProfile rows base k11 a b c d j
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7
  fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7
  gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7
  hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7
  efixed : e.val=1-(mode a c).val
  q22 : (rows.getD (base+22) []).take 7=row22 (mode a c)
  q23 : (rows.getD (base+23) []).take 7=row23 (mode a c) f
  q24 : (rows.getD (base+24) []).take 7=row24 (mode a c) f g
  q25 : (rows.getD (base+25) []).take 6=row25 (mode a c) f g h
  q25fixed : (rows.getD (base+25) []).take 6=
    [8,12,10,1,2,7+2*(mode a c).val+g.val]
  cut22six : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6=0
  cut23six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0
  cut24six : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1

theorem caps_low11_phase13_seven_eleven_nine_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ ∃ a b c d j e f g h : Fin 2,
      ActualProfile rows base k11 a b c d j e f g h := by
  obtain ⟨hw,a,b,c,d,j,early⟩ := caps_low11_phase13_seven_eleven_nine_early_return
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  obtain ⟨e,ea,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7 := ea
  have efixed : e.val=1-(mode a c).val := ecut.trans early.cut21seven
  have q22 : (rows.getD (base+22) []).take 7=row22 (mode a c) := by
    change (rows.getD (base+22) []).take 7=
      (step 21 ((rows.getD (base+21) []).take 7) e.val).take 7 at e21
    simpa only [early.q21seven,efixed,row22] using e21
  obtain ⟨f,fa,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7 := fa
  have q23 : (rows.getD (base+23) []).take 7=row23 (mode a c) f := by
    change (rows.getD (base+23) []).take 7=
      (step 22 ((rows.getD (base+22) []).take 7) f.val).take 7 at e22
    simpa only [q22,row23] using e22
  obtain ⟨g,ga,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 7 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7 := ga
  have q24 : (rows.getD (base+24) []).take 7=row24 (mode a c) f g := by
    change (rows.getD (base+24) []).take 7=
      (step 23 ((rows.getD (base+23) []).take 7) g.val).take 7 at e23
    simpa only [q23,row24] using e23
  obtain ⟨h,ha,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 7 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have hcut24 : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7 := ha
  have q25 : (rows.getD (base+25) []).take 6=row25 (mode a c) f g h := by
    change (rows.getD (base+25) []).take 6=
      (step 24 ((rows.getD (base+24) []).take 7) h.val).take 6 at e24
    simpa only [q24,row25] using e24
  obtain ⟨_v22,_v23,_v24,v25⟩ := late_rows (mode a c) f g h
  have fixed : (rows.getD (base+25) []).take 6=
      [8,12,10,1,2,7+2*(mode a c).val+g.val] := q25.trans v25
  obtain ⟨v22,v23,v24⟩ := late_cuts (mode a c) f g h
  have cut22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6=0 :=
    (quotient_at _ _ (scalarCarry (base+22)) 6 f.val
      (by rw [row_length width rows hc (base+22) (phase_lt base 22 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<11) hw)
      q22 fcut.symm).trans v22
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 :=
    (quotient_at _ _ (scalarCarry (base+23)) 6 g.val
      (by rw [row_length width rows hc (base+23) (phase_lt base 23 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<11) hw)
      q23 gcut.symm).trans v23
  have cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1 :=
    (quotient_at _ _ (scalarCarry (base+24)) 6 h.val
      (by rw [row_length width rows hc (base+24) (phase_lt base 24 hb (by decide))]
          exact Nat.lt_of_lt_of_le (by decide : 6<11) hw)
      q24 hcut24.symm).trans v24
  exact ⟨hw,a,b,c,d,j,e,f,g,h,{
    early := early
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut24
    efixed := efixed
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    q25fixed := fixed
    cut22six := cut22
    cut23six := cut23
    cut24six := cut24 }⟩

theorem caps_low11_phase13_seven_eleven_nine_return_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧
    (rows.getD (base+25) []).take 5=[8,12,10,1,2] ∧
    ((rows.getD (base+25) []).getD 5 0=7 ∨
     (rows.getD (base+25) []).getD 5 0=8 ∨
     (rows.getD (base+25) []).getD 5 0=9 ∨
     (rows.getD (base+25) []).getD 5 0=10) := by
  obtain ⟨hw,a,b,c,d,j,e,f,g,h,p⟩ := caps_low11_phase13_seven_eleven_nine_two_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have fifth : (rows.getD (base+25) []).take 5=[8,12,10,1,2] := by
    have crop := congrArg (List.take 5) p.q25fixed
    simpa only [List.take_take] using crop
  have value : (rows.getD (base+25) []).getD 5 0=
      7+2*(mode a c).val+g.val :=
    take_value _ _ 6 5 (by decide) p.q25fixed
  exact ⟨hw,fifth,by rw [value]; exact sixth_values (mode a c) g⟩

theorem caps_low11_phase13_seven_eleven_nine_return_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 ∧
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1 := by
  obtain ⟨_hw,_a,_b,_c,_d,_j,_e,_f,_g,_h,p⟩ :=
    caps_low11_phase13_seven_eleven_nine_two_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  exact ⟨p.early.cut21six,p.cut22six,p.cut23six,p.cut24six⟩

#print axioms caps_low11_phase13_seven_eleven_nine_early_return
#print axioms caps_low11_phase13_seven_eleven_nine_two_profile
#print axioms caps_low11_phase13_seven_eleven_nine_return_two
#print axioms caps_low11_phase13_seven_eleven_nine_return_cuts
end W20ScalarT240.Terminal13NineReturnTwo
