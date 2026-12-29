import P196.W20ScalarT240.Terminal13SevenTenHighHighAlgebra
import P196.W20ScalarT240.Terminal13SevenTenFutureActual
import P196.W20ScalarT240.Terminal13SevenTenIncomingActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal13SevenTenHighHigh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal13SevenTenLowHigh (u14 row14 row15 row16 row17)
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

private theorem low_thirteen (l : Nat) (hl : l≤1) :
    (norm [8,6,6,8,7,10,14] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem low_fourteen (l : Nat) (hl : l≤1) :
    (norm [17,12,12,16,15,1,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem actual_fourteen_dead
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,14])
    (q14 : (rows.getD (base+14) []).take 7=[17,12,12,16,15,1,9])
    (cutA : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=0)
    (cutB : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=0)
    (cutC : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0) :
    False := by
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
  have loA : lowCarryAt (rows.getD (base+13) [])
      (leftLow ((base+14)-1) (cut ((base+14)-1))) 7=1 := by
    change (norm ((rows.getD (base+13) []).take 7)
      (leftLow ((base+14)-1) (cut ((base+14)-1)))).2=1
    rw [q13]
    exact low_thirteen _ (leftLow_le_one _ _)
  have loB : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 7=0 := by
    change (norm ((rows.getD (base+14) []).take 7)
      (leftLow (base+14) (cut (base+14)))).2=0
    rw [q14]
    exact low_fourteen _ (leftLow_le_one _ _)
  have value14 : (rows.getD (base+14) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q14
  have previous : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) (7-1)=9 := by
    have rec14 := highDigitAt_eq (rows.getD (base+14) []) (scalarCarry (base+14))
      6 (by rw [ports14.1]; omega)
    rw [value14,cutB] at rec14
    exact rec14
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    e13' e14 clock13 advance13 clock14 advance14 7 (by decide) hw loA
    (by simpa only [prevPhase] using cutA) loB cutB
    (by simpa only [next14] using cutC) previous

structure EarlyForwardProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d e : Fin 2) : Prop where
  q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val]
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  q14 : (rows.getD (base+14) []).take 7=row14 y.val a.val
  q15 : (rows.getD (base+15) []).take 7=row15 y.val a.val b.val
  q16 : (rows.getD (base+16) []).take 7=row16 y.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 6=row17 y.val a.val b.val c.val d.val
  gate13 : (y.val+a.val)/10=1
  gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=1
  gate17 : ((row17 y.val a.val b.val c.val d.val).getD 5 0+e.val)/10=0
  trace : HighRows y.val a.val b.val c.val d.val e.val
  safe : ¬(y.val=14 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0)
  selected : SourceCases y.val a.val b.val c.val d.val e.val
    (t17 y.val a.val b.val c.val d.val)

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (y : Fin 19) (hy : y.val≤16)
    (q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0) :
    ∃ a b c d e : Fin 2, EarlyForwardProfile rows base y a b c d e := by
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7 := aa
  have q14 : (rows.getD (base+14) []).take 7=row14 y.val a.val := by
    change (rows.getD (base+14) []).take 7=
      (step 13 ((rows.getD (base+13) []).take 7) a.val).take 7 at e13
    simpa only [q13,row14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 := ba
  have q15 : (rows.getD (base+15) []).take 7=row15 y.val a.val b.val := by
    change (rows.getD (base+15) []).take 7=
      (step 14 ((rows.getD (base+14) []).take 7) b.val).take 7 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7 := ca
  have q16 : (rows.getD (base+16) []).take 7=row16 y.val a.val b.val c.val := by
    change (rows.getD (base+16) []).take 7=
      (step 15 ((rows.getD (base+15) []).take 7) c.val).take 7 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7 := da
  have q17 : (rows.getD (base+17) []).take 6=row17 y.val a.val b.val c.val d.val := by
    change (rows.getD (base+17) []).take 6=
      (step 16 ((rows.getD (base+16) []).take 7) d.val).take 6 at e16
    simpa only [q16,row17] using e16
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have value13 : (rows.getD (base+13) []).getD 6 0=y.val :=
    take_value _ _ 7 6 (by decide) q13
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=
      ((rows.getD (base+13) []).getD 6 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports13.1]; omega)
  have gate13 : (y.val+a.val)/10=1 := by
    rw [value13,←acut] at rec13
    exact rec13.symm.trans cut13
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have value15 := take_value _ _ 7 6 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=
      ((rows.getD (base+15) []).getD 6 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports15.1]; omega)
  have gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=1 := by
    rw [value15,←ccut] at rec15
    exact rec15.symm.trans cut15
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 6)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := rfl
  have value17 := take_value _ _ 6 5 (by decide) q17
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=
      ((rows.getD (base+17) []).getD 5 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports17.1]; omega)
  have gate17 : ((row17 y.val a.val b.val c.val d.val).getD 5 0+e.val)/10=0 := by
    rw [value17,←ecut] at rec17
    exact rec17.symm.trans cut17
  have checked := early_certificate y a b c d e hy gate13 gate15 gate17
  have safe : ¬(y.val=14 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0) := by
    intro bad
    have fixed13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,14] := by
      simpa only [bad.1] using q13
    have fixed14 : (rows.getD (base+14) []).take 7=[17,12,12,16,15,1,9] := by
      simpa only [bad.1,bad.2.1,u14] using q14.trans checked.1
    exact actual_fourteen_dead width rows hc base hb hw fixed13 fixed14
      (acut.symm.trans bad.2.1) (bcut.symm.trans bad.2.2.1) (ccut.symm.trans bad.2.2.2)
  have selected := remove_shifted_dead y.val a.val b.val c.val d.val e.val _
    (Nat.le_of_lt_succ c.isLt) checked.2.2.2.2 safe
  exact ⟨a,b,c,d,e,q13,acut,bcut,ccut,dcut,ecut,q14,q15,q16,q17,
    gate13,gate15,gate17,checked,safe,selected⟩

structure LateForwardProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 4) (e f g : Fin 2) : Prop where
  q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,14,6+x.val]
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6
  q18 : (rows.getD (base+18) []).take 6=late18 (6+x.val) e.val
  q19 : (rows.getD (base+19) []).take 6=late19 (6+x.val) e.val f.val
  gate17 : (6+x.val+e.val)/10=0
  high19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1

private theorem late_high_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x : Fin 4) (e : Fin 2)
    (ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,14,6+x.val])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0) :
    ∃ f g : Fin 2, LateForwardProfile rows base x e f g := by
  obtain ⟨e',ea,edge17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have ecut' : e'.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := ea
  have esame : e'.val=e.val := ecut'.trans ecut.symm
  have q18 : (rows.getD (base+18) []).take 6=late18 (6+x.val) e.val := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) e'.val).take 6 at edge17
    simpa only [q17,esame,late18] using edge17
  obtain ⟨f,fa,edge18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 := fa
  have q19 : (rows.getD (base+19) []).take 6=late19 (6+x.val) e.val f.val := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) f.val).take 6 at edge18
    simpa only [q18,late19] using edge18
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have value17 : (rows.getD (base+17) []).getD 5 0=6+x.val :=
    take_value _ _ 6 5 (by decide) q17
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=
      ((rows.getD (base+17) []).getD 5 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports17.1]; omega)
  have gate17 : (6+x.val+e.val)/10=0 := by
    rw [value17,←ecut] at rec17
    exact rec17.symm.trans cut17
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6,
    Nat.lt_succ_of_le (ports19.2.2.2.2.1 6)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := rfl
  have value19 := take_value _ _ 6 5 (by decide) q19
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=
      ((rows.getD (base+19) []).getD 5 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports19.1]; omega)
  have high19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 := by
    rw [value19,←gcut] at rec19
    exact rec19.trans (nineteen_high x e f g gate17)
  exact ⟨f,g,q17,ecut,fcut,gcut,q18,q19,gate17,high19⟩

private theorem high_high_e_zero (e g v z : Nat)
    (p : Terminal13SevenTenFuture.Ports 1 1 e g v z) : e=0 := by
  unfold Terminal13SevenTenFuture.Ports at p
  omega

private theorem high_high_eighth (e v z : Nat)
    (p : Terminal13SevenTenFuture.Ports 1 1 e 1 v z) : v=8 ∧ z=1 := by
  unfold Terminal13SevenTenFuture.Ports at p
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k11 : Fin 2) (y : Fin 19) (a b c d e f g : Fin 2) (x : Fin 4) : Prop where
  prior_future : ∃ a0 b0 c0 d0 e0 f0 g0 h0 z0 : Fin 2,
    Terminal13SevenTenFuture.ActualProfile width rows base a0 b0 c0 d0 e0 f0 g0 h0 z0
  prior_incoming : ∃ j0 i0 : Fin 2, ∃ p0 q0 r0 : Fin 19, ∃ b0 c0 d0 : Fin 2,
    Terminal13SevenTenIncoming.ActualProfile width rows base k11 j0 i0 p0 q0 r0 y b0 c0 d0
  width_eight : 8≤width
  yval : y.val=(rows.getD (base+13) []).getD 6 0
  early : EarlyForwardProfile rows base y a b c d e
  late : LateForwardProfile rows base x e f g
  xvalue : 6+x.val=t17 y.val a.val b.val c.val d.val
  q21 : (rows.getD (base+21) []).take 4=[9,5,13,8]
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=1

theorem caps_low11_phase13_seven_ten_high_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) :
    ∃ y : Fin 19, ∃ a b c d e f g : Fin 2, ∃ x : Fin 4,
      ActualProfile width rows base k11 y a b c d e f g x := by
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,z0,prior⟩ :=
    Terminal13SevenTenFuture.caps_low11_phase13_seven_ten_profile
      width rows hc base hb k11 hentry hfifth hsixth
  obtain ⟨j0,i0,p0,q0,r0,y,b12,c12,d12,incoming⟩ :=
    Terminal13SevenTenIncoming.caps_low11_phase13_seven_ten_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth
  have hw := incoming.width_eight
  have a_one : a0.val=1 := prior.early.acut.trans cut13
  have c_one : c0.val=1 := prior.early.ccut.trans cut15
  have selected : Terminal13SevenTenFuture.Ports 1 1 e0.val g0.val
      ((rows.getD (base+21) []).getD 3 0) z0.val := by
    simpa only [a_one,c_one] using prior.late.selected
  have e_zero := high_high_e_zero _ _ _ _ selected
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0 :=
    prior.late.ecut.symm.trans e_zero
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val] := by
    rw [take_succ_getD _ 6 (by rw [ports13.1]; omega),prior.early.q13,←incoming.yval]
    rfl
  obtain ⟨a,b,c,d,e,early⟩ := early_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) y incoming.source_bounds.2 q13seven cut13 cut15 cut17
  have bounds := source_bounds y.val a.val b.val c.val d.val e.val _
    (Nat.le_of_lt_succ d.isLt) early.selected
  let t0 : Nat := t17 y.val a.val b.val c.val d.val
  let x : Fin 4 := ⟨t0-6,by
    change t17 y.val a.val b.val c.val d.val-6<4
    omega⟩
  have xvalue : 6+x.val=t17 y.val a.val b.val c.val d.val := by
    change 6+(t17 y.val a.val b.val c.val d.val-6)=t17 y.val a.val b.val c.val d.val
    omega
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,14,6+x.val] := by
    rw [xvalue]
    exact early.q17.trans early.trace.2.2.2.1
  obtain ⟨f,g,late⟩ := late_high_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) x e early.ecut q17six cut17
  have g_one : g0.val=1 := prior.late.gcut.trans late.high19
  have selected_high : Terminal13SevenTenFuture.Ports 1 1 e0.val 1
      ((rows.getD (base+21) []).getD 3 0) z0.val := by
    simpa only [g_one] using selected
  have eighth := high_high_eighth _ _ _ selected_high
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have q21four : (rows.getD (base+21) []).take 4=[9,5,13,8] := by
    rw [take_succ_getD _ 3 (by rw [ports21.1]; omega),prior.late.triple21,eighth.1]
    rfl
  exact ⟨y,a,b,c,d,e,f,g,x,
    ⟨a0,b0,c0,d0,e0,f0,g0,h0,z0,prior⟩,
    ⟨j0,i0,p0,q0,r0,b12,c12,d12,incoming⟩,
    hw,incoming.yval,early,late,xvalue,q21four,prior.late.zcut.symm.trans eighth.2⟩

theorem caps_low11_phase13_seven_ten_high_high_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 →
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1 →
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 := by
  intro cut13 cut15
  obtain ⟨y,a,b,c,d,e,f,g,x,p⟩ := caps_low11_phase13_seven_ten_high_high_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15
  exact p.late.high19

theorem caps_low11_phase13_seven_ten_high_high_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 ∧
     highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) →
    (rows.getD (base+13) []).getD 6 0=13 ∨
    (rows.getD (base+13) []).getD 6 0=14 := by
  intro cuts
  obtain ⟨y,a,b,c,d,e,f,g,x,p⟩ := caps_low11_phase13_seven_ten_high_high_profile
    width rows hc base hb k11 hentry hfifth hsixth cuts.1 cuts.2
  have hy : y.val=13 ∨ y.val=14 := by
    rcases p.early.selected with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  simpa only [p.yval] using hy

theorem caps_low11_phase13_seven_ten_refined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    RefinedPorts
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)
      (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
      ((rows.getD (base+21) []).getD 3 0)
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4) := by
  have coarse := Terminal13SevenTenFuture.caps_low11_phase13_seven_ten_ports
    width rows hc base hb k11 hentry hfifth hsixth
  exact ports_refine _ _ _ _ _ _ coarse
    (caps_low11_phase13_seven_ten_high_high_carry width rows hc base hb k11 hentry hfifth hsixth)

#print axioms caps_low11_phase13_seven_ten_high_high_profile
#print axioms caps_low11_phase13_seven_ten_high_high_carry
#print axioms caps_low11_phase13_seven_ten_high_high_seventh_values
#print axioms caps_low11_phase13_seven_ten_refined_ports
end W20ScalarT240.Terminal13SevenTenHighHigh
