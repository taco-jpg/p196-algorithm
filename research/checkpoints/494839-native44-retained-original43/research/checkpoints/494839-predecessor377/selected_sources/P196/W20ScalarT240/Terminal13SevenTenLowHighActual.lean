import P196.W20ScalarT240.Terminal13SevenTenLowHighAlgebra
import P196.W20ScalarT240.Terminal13SevenTenFutureActual
import P196.W20ScalarT240.Terminal13SevenTenIncomingActual
import P196.W20ScalarT240.Terminal25TenFullActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal13SevenTenLowHigh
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
    (norm [17,12,12,16,15,0,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem actual_fourteen_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q14 : (rows.getD (base+14) []).take 7=[17,12,12,16,15,0,9])
    (cutB : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7=1)
    (cutC : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=1) :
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
  have lo : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 7=0 := by
    change (norm ((rows.getD (base+14) []).take 7)
      (leftLow (base+14) (cut (base+14)))).2=0
    rw [q14]
    exact low_fourteen _ (leftLow_le_one _ _)
  have value14 : (rows.getD (base+14) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q14
  have previous : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) (7-1)=0 := by
    have rec14 := highDigitAt_eq (rows.getD (base+14) []) (scalarCarry (base+14))
      6 (by rw [ports14.1]; omega)
    rw [value14,cutB] at rec14
    exact rec14
  exact ShiftedColumnTrap.shifted_no_trap width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    e13' e14 clock13 advance13 clock14 advance14 7 (by decide) hw lo cutB
    (by simpa only [next14] using cutC) previous

structure EarlyForwardProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val]
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7
  q14 : (rows.getD (base+14) []).take 7=row14 y.val a.val
  q15 : (rows.getD (base+15) []).take 7=row15 y.val a.val b.val
  q16 : (rows.getD (base+16) []).take 7=row16 y.val a.val b.val c.val
  q17 : (rows.getD (base+17) []).take 6=row17 y.val a.val b.val c.val d.val
  gate13 : (y.val+a.val)/10=0
  gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=1
  trace : EarlyRows y.val a.val b.val c.val d.val
  safe : ¬(y.val=9 ∧ a.val=0 ∧ b.val=1 ∧ c.val=1)
  small : t17 y.val a.val b.val c.val d.val=4 ∨
    t17 y.val a.val b.val c.val d.val=5

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (y : Fin 19) (hy : 5≤y.val)
    (q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) :
    ∃ a b c d : Fin 2, EarlyForwardProfile rows base y a b c d := by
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
  have gate13 : (y.val+a.val)/10=0 := by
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
  have checked := early_certificate y a b c d hy gate13 gate15
  have safe : ¬(y.val=9 ∧ a.val=0 ∧ b.val=1 ∧ c.val=1) := by
    intro bad
    have fixed14 : (rows.getD (base+14) []).take 7=[17,12,12,16,15,0,9] := by
      simpa only [bad.1,bad.2.1,u14] using q14.trans checked.1
    exact actual_fourteen_trap width rows hc base hb hw fixed14
      (bcut.symm.trans bad.2.2.1) (ccut.symm.trans bad.2.2.2)
  have small := early_small y.val a.val b.val c.val d.val _ 
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) checked.2.2.2.2 safe
  exact ⟨a,b,c,d,q13,acut,bcut,ccut,dcut,q14,q15,q16,q17,
    gate13,gate15,checked,safe,small⟩

structure TailActualProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (i j k l : Fin 2) : Prop where
  prior21 : Terminal21ThirteenLowFourth.ActualReducedRows rows base
  tval : t.val=(rows.getD (base+21) []).getD 4 0
  icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5
  jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5
  kcut : k.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5
  lcut : l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,t.val]
  q22 : (rows.getD (base+22) []).take 5=Terminal17FifteenFuture.tail22 2 t i
  q23 : (rows.getD (base+23) []).take 5=Terminal17FifteenFuture.tail23 2 t i j
  q24 : (rows.getD (base+24) []).take 5=Terminal17FifteenFuture.tail24 2 t i j k
  q25 : (rows.getD (base+25) []).take 4=Terminal17FifteenFuture.tail25 2 t i j k l
  gate21 : (t.val+i.val)/10=1
  gate23 : ((Terminal17FifteenFuture.tail23 2 t i j).getD 4 0+k.val)/10=0
  fourth_values : Terminal17FifteenFuture.FourthValues 2
    ((Terminal17FifteenFuture.tail25 2 t i j k l).getD 3 0)
  selection : Terminal17FifteenFuture.TailSelected 2 t.val i.val j.val k.val l.val
  future25 : Terminal25TenFull.ActualProfile rows base

private theorem eighth_tail_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q21four : (rows.getD (base+21) []).take 4=[9,5,13,8])
    (prior : Terminal21ThirteenLowFourth.ActualReducedRows rows base) :
    ∃ t : Fin 19, ∃ i j k l : Fin 2, TailActualProfile rows base t i j k l := by
  have value21 : (rows.getD (base+21) []).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) q21four
  have coarse : Terminal21ThirteenLowFourth.ReducedProfile 8
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
      (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
      (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
      (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4)
      ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
      ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3) := by
    simpa only [Terminal21ThirteenLowFourth.ActualReducedRows,value21] using prior
  have fixed := eighth_reduced_ports _ _ _ _ _ _ _ _ coarse
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let t0 := (rows.getD (base+21) []).getD 4 0
  have q21five0 : (rows.getD (base+21) []).take 5=[9,5,13,8,t0] := by
    rw [take_succ_getD _ 4 (by rw [ports21.1]; omega),q21four]
    rfl
  have tb : t0≤18 := ports21.2.2.1 t0
    (List.mem_of_mem_take (by rw [q21five0]; simp))
  let t : Fin 19 := ⟨t0,Nat.lt_succ_of_le tb⟩
  have tval : t.val=(rows.getD (base+21) []).getD 4 0 := rfl
  have q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,t.val] := q21five0
  obtain ⟨i,ia,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := ia
  have q22 : (rows.getD (base+22) []).take 5=Terminal17FifteenFuture.tail22 2 t i := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) i.val).take 5 at e21
    simpa only [q21five,Terminal17FifteenFuture.tail22] using e21
  obtain ⟨j,ja,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := ja
  have q23 : (rows.getD (base+23) []).take 5=Terminal17FifteenFuture.tail23 2 t i j := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) j.val).take 5 at e22
    simpa only [q22,Terminal17FifteenFuture.tail23] using e22
  obtain ⟨k,ka,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have kcut : k.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 := ka
  have q24 : (rows.getD (base+24) []).take 5=Terminal17FifteenFuture.tail24 2 t i j k := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) k.val).take 5 at e23
    simpa only [q23,Terminal17FifteenFuture.tail24] using e23
  obtain ⟨l,la,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have lcut : l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5 := la
  have q25 : (rows.getD (base+25) []).take 4=Terminal17FifteenFuture.tail25 2 t i j k l := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) l.val).take 4 at e24
    simpa only [q24,Terminal17FifteenFuture.tail25] using e24
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports21.1]; omega)
  have gate21 : (t.val+i.val)/10=1 := by
    rw [←tval,←icut] at rec21
    exact rec21.symm.trans fixed.1
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have value23 := take_value _ _ 5 4 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((rows.getD (base+23) []).getD 4 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports23.1]; omega)
  have gate23 : ((Terminal17FifteenFuture.tail23 2 t i j).getD 4 0+k.val)/10=0 := by
    rw [value23,←kcut] at rec23
    exact rec23.symm.trans fixed.2.1
  have third25 : (rows.getD (base+25) []).getD 2 0=10 :=
    take_value _ _ 3 2 (by decide) fixed.2.2
  have future := Terminal25TenFull.caps_phase25_ten_full_profile width rows hc base hb third25
  have fourth_values := Terminal17FifteenFuture.ten_fourth_values
    (2 : Fin 3) (by decide) _ _ _ _ _ _ _ _ future
  have value25 := take_value _ _ 4 3 (by decide) q25
  rw [value25] at fourth_values
  have selected := Terminal17FifteenFuture.tail_certificate (2 : Fin 3) t i j k l
    (by simpa only [Terminal17FifteenFuture.cut21] using gate21)
    (by simpa only [Terminal17FifteenFuture.cut23] using gate23) fourth_values
  exact ⟨t,i,j,k,l,prior,tval,icut,jcut,kcut,lcut,q21five,q22,q23,q24,q25,
    gate21,gate23,fourth_values,selected,future⟩

structure LateForwardProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 2) (e f g h : Fin 2) (t : Fin 19) (i j k l : Fin 2) : Prop where
  q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,12,4+x.val]
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6
  hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6
  q18 : (rows.getD (base+18) []).take 6=late18 (4+x.val) e.val
  q19 : (rows.getD (base+19) []).take 6=late19 (4+x.val) e.val f.val
  q20 : (rows.getD (base+20) []).take 6=late20 (4+x.val) e.val f.val g.val
  q21 : (rows.getD (base+21) []).take 5=late21 (4+x.val) e.val f.val g.val h.val
  gate19 : ((late19 (4+x.val) e.val f.val).getD 5 0+g.val)/10=0
  tail : TailActualProfile rows base t i j k l
  trace : LateRows (4+x.val) e.val f.val g.val h.val i.val j.val k.val l.val

private theorem late_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x : Fin 2)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,12,4+x.val])
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=0)
    (q21four : (rows.getD (base+21) []).take 4=[9,5,13,8])
    (prior : Terminal21ThirteenLowFourth.ActualReducedRows rows base) :
    ∃ e f g h : Fin 2, ∃ t : Fin 19, ∃ i j k l : Fin 2,
      LateForwardProfile rows base x e f g h t i j k l := by
  obtain ⟨e,ea,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := ea
  have q18 : (rows.getD (base+18) []).take 6=late18 (4+x.val) e.val := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) e.val).take 6 at e17
    simpa only [q17,late18] using e17
  obtain ⟨f,fa,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 := fa
  have q19 : (rows.getD (base+19) []).take 6=late19 (4+x.val) e.val f.val := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) f.val).take 6 at e18
    simpa only [q18,late19] using e18
  obtain ⟨g,ga,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := ga
  have q20 : (rows.getD (base+20) []).take 6=late20 (4+x.val) e.val f.val g.val := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) g.val).take 6 at e19
    simpa only [q19,late20] using e19
  obtain ⟨h,ha,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 := ha
  have q21 : (rows.getD (base+21) []).take 5=late21 (4+x.val) e.val f.val g.val h.val := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) h.val).take 5 at e20
    simpa only [q20,late21] using e20
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have value19 := take_value _ _ 6 5 (by decide) q19
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=
      ((rows.getD (base+19) []).getD 5 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports19.1]; omega)
  have gate19 : ((late19 (4+x.val) e.val f.val).getD 5 0+g.val)/10=0 := by
    rw [value19,←gcut] at rec19
    exact rec19.symm.trans cut19
  obtain ⟨t,i,j,k,l,tail⟩ := eighth_tail_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) q21four prior
  have value21 := take_value _ _ 5 4 (by decide) q21
  have tvalue : t.val=(late21 (4+x.val) e.val f.val g.val h.val).getD 4 0 :=
    tail.tval.trans value21
  have selected : Terminal17FifteenFuture.TailSelected 2
      ((late21 (4+x.val) e.val f.val g.val h.val).getD 4 0)
      i.val j.val k.val l.val := by
    simpa only [tvalue] using tail.selection
  have checked := late_certificate x e f g h i j k l gate19 selected
  exact ⟨e,f,g,h,t,i,j,k,l,q17,ecut,fcut,gcut,hcut,q18,q19,q20,q21,gate19,tail,checked⟩

private theorem low_high_ports (e g v z : Nat)
    (p : Terminal13SevenTenFuture.Ports 0 1 e g v z) :
    e=0 ∧ g=0 ∧ v=8 ∧ z=1 := by
  unfold Terminal13SevenTenFuture.Ports at p
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k11 : Fin 2) (y : Fin 19) (a b c d x e f g h : Fin 2)
    (t : Fin 19) (i j k l : Fin 2) : Prop where
  prior_future : ∃ a0 b0 c0 d0 e0 f0 g0 h0 z0 : Fin 2,
    Terminal13SevenTenFuture.ActualProfile width rows base a0 b0 c0 d0 e0 f0 g0 h0 z0
  prior_incoming : ∃ j0 i0 : Fin 2, ∃ p0 q0 r0 : Fin 19, ∃ b0 c0 d0 : Fin 2,
    Terminal13SevenTenIncoming.ActualProfile width rows base k11 j0 i0 p0 q0 r0 y b0 c0 d0
  width_eight : 8≤width
  yval : y.val=(rows.getD (base+13) []).getD 6 0
  early : EarlyForwardProfile rows base y a b c d
  late : LateForwardProfile rows base x e f g h t i j k l
  source_cases : SourceCases y.val a.val b.val c.val d.val
  q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,12,5]
  q18 : (rows.getD (base+18) []).take 6=[1,15,12,17,4,11]
  q19 : (rows.getD (base+19) []).take 6=[6,7,9,11,12,6]
  q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,5,13+g.val]
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,9+g.val]
  e_zero : e.val=0
  complement : i.val+g.val=1
  k_zero : k.val=0
  l_one : l.val=1
  g_zero_j_one : g.val=0 → j.val=1

theorem caps_low11_phase13_seven_ten_low_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) :
    ∃ y : Fin 19, ∃ a b c d x e f g h : Fin 2, ∃ t : Fin 19, ∃ i j k l : Fin 2,
      ActualProfile width rows base k11 y a b c d x e f g h t i j k l := by
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,z0,prior⟩ :=
    Terminal13SevenTenFuture.caps_low11_phase13_seven_ten_profile
      width rows hc base hb k11 hentry hfifth hsixth
  obtain ⟨j0,i0,p0,q0,r0,y,b12,c12,d12,incoming⟩ :=
    Terminal13SevenTenIncoming.caps_low11_phase13_seven_ten_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth
  have hw := incoming.width_eight
  have a_zero : a0.val=0 := prior.early.acut.trans cut13
  have c_one : c0.val=1 := prior.early.ccut.trans cut15
  have selected : Terminal13SevenTenFuture.Ports 0 1 e0.val g0.val
      ((rows.getD (base+21) []).getD 3 0) z0.val := by
    simpa only [a_zero,c_one] using prior.late.selected
  have coarse := low_high_ports _ _ _ _ selected
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val] := by
    rw [take_succ_getD _ 6 (by rw [ports13.1]; omega),prior.early.q13,←incoming.yval]
    rfl
  obtain ⟨a,b,c,d,early⟩ := early_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) y incoming.source_bounds.1 q13seven cut13 cut15
  let t0 : Nat := t17 y.val a.val b.val c.val d.val
  have t_bounds : 4≤t0 ∧ t0≤5 := by
    change 4≤t17 y.val a.val b.val c.val d.val ∧
      t17 y.val a.val b.val c.val d.val≤5
    rcases early.small with h | h <;> omega
  let x : Fin 2 := ⟨t0-4,by omega⟩
  have xvalue : 4+x.val=t0 := by
    change 4+(t0-4)=t0
    omega
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,12,4+x.val] := by
    rw [xvalue]
    exact early.q17.trans early.trace.2.2.2.1
  have cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=0 :=
    prior.late.gcut.symm.trans coarse.2.1
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have q21four : (rows.getD (base+21) []).take 4=[9,5,13,8] := by
    rw [take_succ_getD _ 3 (by rw [ports21.1]; omega),prior.late.triple21,coarse.2.2.1]
    rfl
  obtain ⟨e,f,g,h,t,i,j,k,l,late⟩ := late_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) x q17six cut19 q21four prior.late.reduced21
  rcases late.trace with ⟨five,e_zero,complement,k_zero,l_one,g_zero_j_one,
    literal18,literal19,literal20,literal21⟩
  have t_five : t17 y.val a.val b.val c.val d.val=5 := xvalue.symm.trans five
  have early_cases : EarlyCases y.val a.val b.val c.val d.val 5 := by
    simpa only [t_five] using early.trace.2.2.2.2
  have source_cases := source_when_five _ _ _ _ _ early_cases
  refine ⟨y,a,b,c,d,x,e,f,g,h,t,i,j,k,l,?_⟩
  exact {
    prior_future := ⟨a0,b0,c0,d0,e0,f0,g0,h0,z0,prior⟩
    prior_incoming := ⟨j0,i0,p0,q0,r0,b12,c12,d12,incoming⟩
    width_eight := hw
    yval := incoming.yval
    early := early
    late := late
    source_cases := source_cases
    q17 := by simpa only [five] using q17six
    q18 := late.q18.trans literal18
    q19 := late.q19.trans literal19
    q20 := late.q20.trans literal20
    q21 := late.q21.trans literal21
    e_zero := e_zero
    complement := complement
    k_zero := k_zero
    l_one := l_one
    g_zero_j_one := g_zero_j_one }

theorem caps_low11_phase13_seven_ten_low_high_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∧
     highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) →
    SourceCases ((rows.getD (base+13) []).getD 6 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)
      (highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7) ∧
    (rows.getD (base+17) []).take 6=[10,7,6,8,12,5] ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5+
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 ∧
    (rows.getD (base+21) []).getD 4 0=
      9+highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := by
  intro cuts
  obtain ⟨y,a,b,c,d,x,e,f,g,h,t,i,j,k,l,p⟩ :=
    caps_low11_phase13_seven_ten_low_high_profile
      width rows hc base hb k11 hentry hfifth hsixth cuts.1 cuts.2
  have source_cases : SourceCases ((rows.getD (base+13) []).getD 6 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)
      (highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7) := by
    simpa only [p.yval,p.early.acut,p.early.bcut,p.early.ccut,p.early.dcut]
      using p.source_cases
  have complement : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5+
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 := by
    simpa only [p.late.tail.icut,p.late.gcut] using p.complement
  have value21 : (rows.getD (base+21) []).getD 4 0=9+g.val :=
    take_value _ _ 5 4 (by decide) p.q21
  refine ⟨source_cases,p.q17,p.late.ecut.symm.trans p.e_zero,complement,
    p.late.tail.kcut.symm.trans p.k_zero,p.late.tail.lcut.symm.trans p.l_one,?_⟩
  simpa only [p.late.gcut] using value21

theorem caps_low11_phase13_seven_ten_low_high_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∧
     highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1) →
    (rows.getD (base+21) []).getD 4 0=9 ∨
    (rows.getD (base+21) []).getD 4 0=10 := by
  intro cuts
  obtain ⟨y,a,b,c,d,x,e,f,g,h,t,i,j,k,l,p⟩ :=
    caps_low11_phase13_seven_ten_low_high_profile
      width rows hc base hb k11 hentry hfifth hsixth cuts.1 cuts.2
  have value21 : (rows.getD (base+21) []).getD 4 0=9+g.val :=
    take_value _ _ 5 4 (by decide) p.q21
  have gb := g.isLt
  omega

#print axioms caps_low11_phase13_seven_ten_low_high_profile
#print axioms caps_low11_phase13_seven_ten_low_high_ports
#print axioms caps_low11_phase13_seven_ten_low_high_fifth_values
end W20ScalarT240.Terminal13SevenTenLowHigh
