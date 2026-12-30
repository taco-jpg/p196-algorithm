import P196.W20ScalarT240.Terminal13SevenTenThirteenNextAlgebra
import P196.W20ScalarT240.Terminal13SevenTenLowLowActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenNext
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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

private theorem phases_fourteen (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+14)-1=base+13 ∧ (base+13+1)%240=base+14 ∧
    (base+14+1)%240=base+15 ∧ base+13<240 ∧ base+14<240 ∧
    clock ((base+14)-1)=0 ∧ advance ((base+14)-1)≠1 ∧
    clock (base+14)=1 ∧ advance (base+14)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_fourteen (l : Nat) (hl : l≤1) :
    (norm [17,12,12,16,15,0,18,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem actual_fourteen_dual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q14 : (rows.getD (base+14) []).take 8=[17,12,12,16,15,0,18,9])
    (cutB : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8=0)
    (cutC : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=0) : False := by
  obtain ⟨prevPhase,next13,next14,lt13,lt14,clock13,advance13,clock14,advance14⟩ :=
    phases_fourteen base hb
  have e13 := actual_edge width rows hc (base+13) lt13
  rw [next13] at e13
  have e13' : edgeB width ((base+14)-1)
      (rows.getD (base+13) []) (rows.getD (base+14) [])=true := by
    simpa only [prevPhase] using e13
  have e14 := actual_edge width rows hc (base+14) lt14
  rw [next14] at e14
  have ports14 := edge_ports width (base+14) _ _ e14
  have low : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 8=1 := by
    change (norm ((rows.getD (base+14) []).take 8)
      (leftLow (base+14) (cut (base+14)))).2=1
    rw [q14]
    exact low_fourteen _ (leftLow_le_one _ _)
  have value14 : (rows.getD (base+14) []).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) q14
  have previous : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) (8-1)=9 := by
    have rec14 := highDigitAt_eq (rows.getD (base+14) []) (scalarCarry (base+14))
      7 (by rw [ports14.1]; omega)
    rw [value14,cutB] at rec14
    exact rec14
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    e13' e14 clock13 advance13 clock14 advance14 8 (by decide) hw low cutB
    (by simpa only [next14] using cutC) previous

structure EarlyForwardProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,7,10,8,x.val]
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7
  q14 : (rows.getD (base+14) []).take 8=row14 x.val a.val
  q15 : (rows.getD (base+15) []).take 8=row15 x.val a.val b.val
  q16 : (rows.getD (base+16) []).take 8=row16 x.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 7=row17 x.val a.val b.val c.val d.val
  gate13 : (x.val+a.val)/10=1
  gate15 : ((row15 x.val a.val b.val).getD 7 0+c.val)/10=0
  gate17 : ((row17 x.val a.val b.val c.val d.val).getD 6 0+e.val)/10=1
  trace : EarlyRows x.val a.val b.val c.val d.val
  safe : ¬(u14 x.val a.val=9 ∧ b.val=0 ∧ c.val=0)
  selected : SourceCases x.val a.val b.val c.val (t17 x.val a.val b.val c.val d.val)

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (x : Fin 19)
    (q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,7,10,8,x.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) :
    ∃ a b c d e : Fin 2, EarlyForwardProfile rows base x a b c d e := by
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8 := aa
  have q14 : (rows.getD (base+14) []).take 8=row14 x.val a.val := by
    change (rows.getD (base+14) []).take 8=
      (step 13 ((rows.getD (base+13) []).take 8) a.val).take 8 at e13
    simpa only [q13,row14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 8 (by decide) hw 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8 := ba
  have q15 : (rows.getD (base+15) []).take 8=row15 x.val a.val b.val := by
    change (rows.getD (base+15) []).take 8=
      (step 14 ((rows.getD (base+14) []).take 8) b.val).take 8 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 8 (by decide) hw 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8 := ca
  have q16 : (rows.getD (base+16) []).take 8=row16 x.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 8=
      (step 15 ((rows.getD (base+15) []).take 8) c.val).take 8 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 := da
  have q17 : (rows.getD (base+17) []).take 7=row17 x.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 7=
      (step 16 ((rows.getD (base+16) []).take 8) d.val).take 7 at e16
    simpa only [q16,row17] using e16
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have value13 : (rows.getD (base+13) []).getD 7 0=x.val :=
    take_value _ _ 8 7 (by decide) q13
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=
      ((rows.getD (base+13) []).getD 7 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports13.1]; omega)
  have gate13 : (x.val+a.val)/10=1 := by
    rw [value13,←acut] at rec13
    exact rec13.symm.trans cut13
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have value15 := take_value _ _ 8 7 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=
      ((rows.getD (base+15) []).getD 7 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports15.1]; omega)
  have gate15 : ((row15 x.val a.val b.val).getD 7 0+c.val)/10=0 := by
    rw [value15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 7)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := rfl
  have value17 := take_value _ _ 7 6 (by decide) q17
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=
      ((rows.getD (base+17) []).getD 6 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports17.1]; omega)
  have gate17 : ((row17 x.val a.val b.val c.val d.val).getD 6 0+e.val)/10=1 := by
    rw [value17,←ecut] at rec17
    exact rec17.symm.trans cut17
  have checked := early_certificate x a b c d gate13 gate15
  have safe : ¬(u14 x.val a.val=9 ∧ b.val=0 ∧ c.val=0) := by
    intro bad
    have fixed14 : (rows.getD (base+14) []).take 8=[17,12,12,16,15,0,18,9] := by
      simpa only [bad.1] using q14.trans checked.1
    exact actual_fourteen_dual width rows hc base hb hw fixed14
      (bcut.symm.trans bad.2.1) (ccut.symm.trans bad.2.2)
  have selected := remove_dual x.val a.val b.val c.val _
    (Nat.le_of_lt_succ c.isLt) checked.2.2.2.2 safe
  exact ⟨a,b,c,d,e,q13,acut,bcut,ccut,dcut,ecut,q14,q15,q16,q17,
    gate13,gate15,gate17,checked,safe,selected⟩

structure LateForwardProfile (rows : List (List Nat)) (base : Nat)
    (z e f g h i : Fin 2) : Prop where
  q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17+z.val]
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7
  fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7
  hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7
  icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6
  q18 : (rows.getD (base+18) []).take 7=late18 z.val e.val
  q19 : (rows.getD (base+19) []).take 7=late19 z.val e.val f.val
  q20 : (rows.getD (base+20) []).take 7=late20 z.val e.val f.val g.val
  q21 : (rows.getD (base+21) []).take 6=late21 z.val e.val f.val g.val h.val
  trace : LateRows z.val e.val f.val g.val h.val
  cut18_six : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=1
  cut19_six : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1
  cut20_six : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=1
  cut21_five : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0
  gate21 : (value21 z.val e.val g.val h.val+i.val)/10=0
  selected : NextCases z.val e.val g.val i.val (value21 z.val e.val g.val h.val)

private theorem late_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (z e : Fin 2)
    (ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)
    (q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17+z.val])
    (cut21_from19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 →
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0) :
    ∃ f g h i : Fin 2, LateForwardProfile rows base z e f g h i := by
  obtain ⟨e',ea,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw 7 (by decide)
  have ecut' : e'.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := ea
  have esame : e'.val=e.val := ecut'.trans ecut.symm
  have q18 : (rows.getD (base+18) []).take 7=late18 z.val e.val := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) e'.val).take 7 at e17
    simpa only [q17,esame,late18] using e17
  obtain ⟨f,fa,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw 7 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7 := fa
  have q19 : (rows.getD (base+19) []).take 7=late19 z.val e.val f.val := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) f.val).take 7 at e18
    simpa only [q18,late19] using e18
  obtain ⟨g,ga,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw 7 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 := ga
  have q20 : (rows.getD (base+20) []).take 7=late20 z.val e.val f.val g.val := by
    change (rows.getD (base+20) []).take 7=
      (step 19 ((rows.getD (base+19) []).take 7) g.val).take 7 at e19
    simpa only [q19,late20] using e19
  obtain ⟨h,ha,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw 6 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7 := ha
  have q21 : (rows.getD (base+21) []).take 6=late21 z.val e.val f.val g.val h.val := by
    change (rows.getD (base+21) []).take 6=
      (step 20 ((rows.getD (base+20) []).take 7) h.val).take 6 at e20
    simpa only [q20,late21] using e20
  have checked := late_trace z e f g h
  have carry_values := late_old_carries z e f g
  have ports18 := edge_ports width (base+18) _ _
    (actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide)))
  have value18 : (rows.getD (base+18) []).getD 6 0=15+2*z.val+e.val :=
    take_value _ _ 7 6 (by decide) (q18.trans checked.1)
  have rec18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=
      ((rows.getD (base+18) []).getD 6 0+
        highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports18.1]; omega)
  have cut18six : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=1 := by
    rw [value18,←fcut] at rec18
    exact rec18.trans carry_values.1
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have value19 : (rows.getD (base+19) []).getD 6 0=14+2*z.val+e.val :=
    take_value _ _ 7 6 (by decide) (q19.trans checked.2.1)
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=
      ((rows.getD (base+19) []).getD 6 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports19.1]; omega)
  have cut19six : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 := by
    rw [value19,←gcut] at rec19
    exact rec19.trans carry_values.2
  have cut21five := cut21_from19 cut19six
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let i : Fin 2 := ⟨highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6,
    Nat.lt_succ_of_le (ports21.2.2.2.2.1 6)⟩
  have icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := rfl
  have value21' : (rows.getD (base+21) []).getD 5 0=value21 z.val e.val g.val h.val :=
    take_value _ _ 6 5 (by decide) (q21.trans checked.2.2.2)
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=
      ((rows.getD (base+21) []).getD 5 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports21.1]; omega)
  have gate21 : (value21 z.val e.val g.val h.val+i.val)/10=0 := by
    rw [value21',←icut] at rec21
    exact rec21.symm.trans cut21five
  have selected := late_select z e g h i gate21
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have value20 : (rows.getD (base+20) []).getD 6 0=u20 z.val e.val g.val :=
    take_value _ _ 7 6 (by decide) (q20.trans checked.2.2.1)
  have rec20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=
      ((rows.getD (base+20) []).getD 6 0+
        highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports20.1]; omega)
  have cut20six : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=1 := by
    rw [value20,←hcut] at rec20
    exact rec20.trans selected.1
  exact ⟨f,g,h,i,q17,ecut,fcut,gcut,hcut,icut,q18,q19,q20,q21,checked,
    cut18six,cut19six,cut20six,cut21five,gate21,selected.2⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k11 : Fin 2) (x : Fin 19) (a b c d e z f g h i : Fin 2) : Prop where
  prior : ∃ y0 : Fin 19, ∃ a0 b0 c0 d0 e0 f0 g0 h0 : Fin 2,
    ∃ t0 : Fin 19, ∃ i0 j0 k0 l0 : Fin 2,
      Terminal13SevenTenLowLow.ActualProfile width rows base k11 y0 a0 b0 c0 d0 e0 ∧
      Terminal13SevenTenLowLow.ThirteenActualProfile rows base e0 f0 g0 h0 t0 i0 j0 k0 l0
  width_eight : 8≤width
  xval : x.val=(rows.getD (base+13) []).getD 7 0
  early : EarlyForwardProfile rows base x a b c d e
  zvalue : 17+z.val=t17 x.val a.val b.val c.val d.val
  late : LateForwardProfile rows base z e f g h i
  q25 : (rows.getD (base+25) []).take 4=[8,12,14,13]

theorem caps_low11_phase13_seven_ten_thirteen_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ∃ x : Fin 19, ∃ a b c d e z f g h i : Fin 2,
      ActualProfile width rows base k11 x a b c d e z f g h i := by
  obtain ⟨y0,a0,b0,c0,d0,e0,f0,g0,h0,t0,i0,j0,k0,l0,old,prior⟩ :=
    Terminal13SevenTenLowLow.caps_low11_phase13_seven_ten_thirteen_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have hw := old.width_eight
  have value17old : (rows.getD (base+17) []).getD 5 0=
      Terminal13SevenTenLowLow.t17 y0.val a0.val b0.val c0.val d0.val :=
    take_value _ _ 6 5 (by decide) (old.early.q17.trans old.early.trace.2.2.2)
  have fixed := old.early.thirteen_source (value17old.symm.trans sixth17)
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,8] := by
    simpa only [fixed.1] using old.early.q13
  have cut13seven : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 :=
    old.early.acut.symm.trans fixed.2.1
  have cut15seven : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0 :=
    old.early.ccut.symm.trans fixed.2.2
  have cut17six : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 :=
    prior.ecut.symm.trans prior.e_one
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let x0 := (rows.getD (base+13) []).getD 7 0
  have q13eight0 : (rows.getD (base+13) []).take 8=[8,6,6,8,7,10,8,x0] := by
    rw [take_succ_getD _ 7 (by rw [ports13.1]; omega),q13seven]
    rfl
  have xb : x0≤18 := ports13.2.2.1 x0 (List.mem_of_mem_take (by rw [q13eight0]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+13) []).getD 7 0 := rfl
  have q13eight : (rows.getD (base+13) []).take 8=[8,6,6,8,7,10,8,x.val] := q13eight0
  obtain ⟨a,b,c,d,e,early⟩ := early_actual width rows hc base hb hw x q13eight
    cut13seven cut15seven cut17six
  have values := source_values _ _ _ _ _ early.selected
  have bounds : 17≤t17 x.val a.val b.val c.val d.val ∧
      t17 x.val a.val b.val c.val d.val≤18 := by
    rcases values.2 with h | h <;> omega
  let z : Fin 2 := ⟨t17 x.val a.val b.val c.val d.val-17,by omega⟩
  have zvalue : 17+z.val=t17 x.val a.val b.val c.val d.val := by
    change 17+(t17 x.val a.val b.val c.val d.val-17)=t17 x.val a.val b.val c.val d.val
    omega
  have q17seven : (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17+z.val] := by
    rw [zvalue]
    exact early.q17.trans early.trace.2.2.2.1
  have cut21_from19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 →
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 := by
    intro high19
    have gone : g0.val=1 := prior.gcut.trans high19
    have complement := prior.complement
    have izero : i0.val=0 := by omega
    exact prior.tail.icut.symm.trans izero
  obtain ⟨f,g,h,i,late⟩ := late_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) z e early.ecut q17seven cut21_from19
  have gone : g0.val=1 := prior.gcut.trans late.cut19_six
  have q25 : (rows.getD (base+25) []).take 4=[8,12,14,13] := by
    simpa only [gone] using prior.q25_literal
  exact ⟨x,a,b,c,d,e,z,f,g,h,i,
    ⟨y0,a0,b0,c0,d0,e0,f0,g0,h0,t0,i0,j0,k0,l0,old,prior⟩,
    hw,xval,early,zvalue,late,q25⟩

theorem caps_low11_phase13_seven_ten_thirteen_next_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ((rows.getD (base+13) []).getD 7 0=9 ∨
     (rows.getD (base+13) []).getD 7 0=10 ∨
     (rows.getD (base+13) []).getD 7 0=14) ∧
    ((rows.getD (base+17) []).getD 6 0=17 ∨
     (rows.getD (base+17) []).getD 6 0=18) ∧
    ((rows.getD (base+21) []).getD 5 0=5 ∨
     (rows.getD (base+21) []).getD 5 0=6 ∨
     (rows.getD (base+21) []).getD 5 0=7 ∨
     (rows.getD (base+21) []).getD 5 0=8 ∨
     (rows.getD (base+21) []).getD 5 0=9) := by
  obtain ⟨x,a,b,c,d,e,z,f,g,h,i,p⟩ := caps_low11_phase13_seven_ten_thirteen_next_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have source := source_values _ _ _ _ _ p.early.selected
  have value17 : (rows.getD (base+17) []).getD 6 0=t17 x.val a.val b.val c.val d.val :=
    take_value _ _ 7 6 (by decide) (p.early.q17.trans p.early.trace.2.2.2.1)
  have value21' : (rows.getD (base+21) []).getD 5 0=value21 z.val e.val g.val h.val :=
    take_value _ _ 6 5 (by decide) (p.late.q21.trans p.late.trace.2.2.2)
  refine ⟨?_,?_,?_⟩
  · simpa only [p.xval] using source.1
  · simpa only [value17] using source.2
  · simpa only [value21'] using next_values _ _ _ _ _ p.late.selected

theorem caps_low11_phase13_seven_ten_thirteen_next_carries
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=1 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=1 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 := by
  obtain ⟨x,a,b,c,d,e,z,f,g,h,i,p⟩ := caps_low11_phase13_seven_ten_thirteen_next_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact ⟨p.late.cut18_six,p.late.cut19_six,p.late.cut20_six,p.late.cut21_five⟩

theorem caps_low11_phase13_seven_ten_thirteen_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    (rows.getD (base+25) []).take 4=[8,12,14,13] := by
  obtain ⟨x,a,b,c,d,e,z,f,g,h,i,p⟩ := caps_low11_phase13_seven_ten_thirteen_next_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact p.q25

#print axioms caps_low11_phase13_seven_ten_thirteen_next_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_next_values
#print axioms caps_low11_phase13_seven_ten_thirteen_next_carries
#print axioms caps_low11_phase13_seven_ten_thirteen_return
end W20ScalarT240.Terminal13SevenTenThirteenNext
