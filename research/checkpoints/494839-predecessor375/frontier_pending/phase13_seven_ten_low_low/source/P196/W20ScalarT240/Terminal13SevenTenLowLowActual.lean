import P196.W20ScalarT240.Terminal13SevenTenLowLowAlgebra
import P196.W20ScalarT240.Terminal13SevenTenFutureActual
import P196.W20ScalarT240.Terminal13SevenTenIncomingActual
import P196.W20ScalarT240.Terminal17SixEightElevenNineExcluded
import P196.W20ScalarT240.Terminal17SixEightElevenTwelveExcluded
import P196.W20ScalarT240.Terminal17SixEightElevenTenElevenActual
import P196.W20ScalarT240.Terminal21SevenEightActual
import P196.W20ScalarT240.Terminal25OtherFourthActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal13SevenTenLowLow
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal13SevenTenLowHigh (u14 v15 w16 row14 row15 row16 row17)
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
    (norm [8,6,6,8,7,10,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem low_fourteen (l : Nat) (hl : l≤1) :
    (norm [17,12,12,16,15,0,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem actual_fourteen_dead
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,9])
    (q14 : (rows.getD (base+14) []).take 7=[17,12,12,16,15,0,9])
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
  gate13 : (y.val+a.val)/10=0
  gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=0
  gate17 : ((row17 y.val a.val b.val c.val d.val).getD 5 0+e.val)/10=1
  trace : EarlyRows y.val a.val b.val c.val d.val
  no_nine : t17 y.val a.val b.val c.val d.val≠9
  no_twelve : t17 y.val a.val b.val c.val d.val≠12
  selected : SourceCases y.val a.val b.val c.val (t17 y.val a.val b.val c.val d.val)
  safe : ¬(y.val=9 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0)
  thirteen_source : t17 y.val a.val b.val c.val d.val=13 →
    y.val=8 ∧ a.val=1 ∧ c.val=0

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (y : Fin 19) (hy : 5≤y.val)
    (q13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1) :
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
  have gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=0 := by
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
  have gate17 : ((row17 y.val a.val b.val c.val d.val).getD 5 0+e.val)/10=1 := by
    rw [value17,←ecut] at rec17
    exact rec17.symm.trans cut17
  have checked := early_certificate y a b c d hy gate13 gate15
  have q17literal : (rows.getD (base+17) []).take 6=
      [10,7,6,8,11,t17 y.val a.val b.val c.val d.val] :=
    q17.trans checked.2.2.2
  have no_nine : t17 y.val a.val b.val c.val d.val≠9 := by
    intro h9
    exact Terminal17SixEightElevenNine.caps_phase17_six_eight_eleven_nine_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw)
      (by simpa only [h9] using q17literal)
  have no_twelve : t17 y.val a.val b.val c.val d.val≠12 := by
    intro h12
    exact Terminal17SixEightElevenTwelve.caps_phase17_six_eight_eleven_twelve_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw)
      (by simpa only [h12] using q17literal)
  have scalar15 : (row15 y.val a.val b.val).getD 6 0=v15 y.val a.val b.val := by
    rw [checked.2.1]
    rfl
  have gate15s : (v15 y.val a.val b.val+c.val)/10=0 := by
    rw [scalar15] at gate15
    exact gate15
  have scalar17 : (row17 y.val a.val b.val c.val d.val).getD 5 0=
      t17 y.val a.val b.val c.val d.val := by
    rw [checked.2.2.2]
    rfl
  have gate17s : (t17 y.val a.val b.val c.val d.val+e.val)/10=1 := by
    rw [scalar17] at gate17
    exact gate17
  have selected := source_certificate y a b c d e hy gate13 gate15s gate17s no_nine no_twelve
  have safe : ¬(y.val=9 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0) := by
    intro bad
    have fixed13 : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,9] := by
      simpa only [bad.1] using q13
    have fixed14 : (rows.getD (base+14) []).take 7=[17,12,12,16,15,0,9] := by
      simpa only [bad.1,bad.2.1,u14] using q14.trans checked.1
    exact actual_fourteen_dead width rows hc base hb hw fixed13 fixed14
      (acut.symm.trans bad.2.1) (bcut.symm.trans bad.2.2.1) (ccut.symm.trans bad.2.2.2)
  have source13 : t17 y.val a.val b.val c.val d.val=13 →
      y.val=8 ∧ a.val=1 ∧ c.val=0 :=
    thirteen_source _ _ _ _ _ selected safe
  exact ⟨a,b,c,d,e,q13,acut,bcut,ccut,dcut,ecut,q14,q15,q16,q17,
    gate13,gate15,gate17,checked,no_nine,no_twelve,selected,safe,source13⟩

structure TailActualProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (i j k l : Fin 2) : Prop where
  prior21 : Terminal21ThirteenLowFourth.ActualReducedRows rows base
  tval : t.val=(rows.getD (base+21) []).getD 4 0
  icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5
  jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5
  kcut : k.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5
  lcut : l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,7,t.val]
  q22 : (rows.getD (base+22) []).take 5=Terminal17FifteenFuture.tail22 1 t i
  q23 : (rows.getD (base+23) []).take 5=Terminal17FifteenFuture.tail23 1 t i j
  q24 : (rows.getD (base+24) []).take 5=Terminal17FifteenFuture.tail24 1 t i j k
  q25 : (rows.getD (base+25) []).take 4=Terminal17FifteenFuture.tail25 1 t i j k l
  gate21 : (t.val+i.val)/10=0
  gate23 : ((Terminal17FifteenFuture.tail23 1 t i j).getD 4 0+k.val)/10=1
  fourth_values : Terminal17FifteenFuture.FourthValues 1
    ((Terminal17FifteenFuture.tail25 1 t i j k l).getD 3 0)
  selection : Terminal17FifteenFuture.TailSelected 1 t.val i.val j.val k.val l.val
  future25 : Terminal25OtherFourth.ActualProfile rows base 14
  eight_zero : t.val=8 → i.val=0

private theorem seventh_tail_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q21four : (rows.getD (base+21) []).take 4=[9,5,13,7])
    (prior : Terminal21ThirteenLowFourth.ActualReducedRows rows base) :
    ∃ t : Fin 19, ∃ i j k l : Fin 2, TailActualProfile rows base t i j k l := by
  have value21 : (rows.getD (base+21) []).getD 3 0=7 :=
    take_value _ _ 4 3 (by decide) q21four
  have coarse : Terminal21ThirteenLowFourth.ReducedProfile 7
      (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
      (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
      (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
      (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4)
      ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
      ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3) := by
    simpa only [Terminal21ThirteenLowFourth.ActualReducedRows,value21] using prior
  have fixed := seventh_reduced_ports _ _ _ _ _ _ _ _ coarse
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let t0 := (rows.getD (base+21) []).getD 4 0
  have q21five0 : (rows.getD (base+21) []).take 5=[9,5,13,7,t0] := by
    rw [take_succ_getD _ 4 (by rw [ports21.1]; omega),q21four]
    rfl
  have tb : t0≤18 := ports21.2.2.1 t0
    (List.mem_of_mem_take (by rw [q21five0]; simp))
  let t : Fin 19 := ⟨t0,Nat.lt_succ_of_le tb⟩
  have tval : t.val=(rows.getD (base+21) []).getD 4 0 := rfl
  have q21five : (rows.getD (base+21) []).take 5=[9,5,13,7,t.val] := q21five0
  obtain ⟨i,ia,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := ia
  have q22 : (rows.getD (base+22) []).take 5=Terminal17FifteenFuture.tail22 1 t i := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) i.val).take 5 at e21
    simpa only [q21five,Terminal17FifteenFuture.tail22] using e21
  obtain ⟨j,ja,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := ja
  have q23 : (rows.getD (base+23) []).take 5=Terminal17FifteenFuture.tail23 1 t i j := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) j.val).take 5 at e22
    simpa only [q22,Terminal17FifteenFuture.tail23] using e22
  obtain ⟨k,ka,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have kcut : k.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 := ka
  have q24 : (rows.getD (base+24) []).take 5=Terminal17FifteenFuture.tail24 1 t i j k := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) k.val).take 5 at e23
    simpa only [q23,Terminal17FifteenFuture.tail24] using e23
  obtain ⟨l,la,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have lcut : l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5 := la
  have q25 : (rows.getD (base+25) []).take 4=Terminal17FifteenFuture.tail25 1 t i j k l := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) l.val).take 4 at e24
    simpa only [q24,Terminal17FifteenFuture.tail25] using e24
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports21.1]; omega)
  have gate21 : (t.val+i.val)/10=0 := by
    rw [←tval,←icut] at rec21
    exact rec21.symm.trans fixed.1
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have value23 := take_value _ _ 5 4 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((rows.getD (base+23) []).getD 4 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports23.1]; omega)
  have gate23 : ((Terminal17FifteenFuture.tail23 1 t i j).getD 4 0+k.val)/10=1 := by
    rw [value23,←kcut] at rec23
    exact rec23.symm.trans fixed.2.1
  have future := Terminal25OtherFourth.caps_phase25_fourteen_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) fixed.2.2
  have fourth_values := Terminal17FifteenFuture.fourteen_fourth_values
    (1 : Fin 3) (by decide) _ _ _ _ _ _ _ _ _ future
  have value25 := take_value _ _ 4 3 (by decide) q25
  rw [value25] at fourth_values
  have selected := Terminal17FifteenFuture.tail_certificate (1 : Fin 3) t i j k l
    (by simpa only [Terminal17FifteenFuture.cut21] using gate21)
    (by simpa only [Terminal17FifteenFuture.cut23] using gate23) fourth_values
  have safe : t.val=8 → i.val=0 := by
    intro ht
    have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
    have not_one : i.val≠1 := by
      intro hi
      exact Terminal21SevenEight.caps_phase21_951378_one_excluded
        width rows hc base hb hw (by simpa only [ht] using q21five)
        (icut.symm.trans hi)
    omega
  exact ⟨t,i,j,k,l,prior,tval,icut,jcut,kcut,lcut,q21five,q22,q23,q24,q25,
    gate21,gate23,fourth_values,selected,future,safe⟩

structure ThirteenActualProfile (rows : List (List Nat)) (base : Nat)
    (e f g h : Fin 2) (t : Fin 19) (i j k l : Fin 2) : Prop where
  q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,13]
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6
  fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6
  hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6
  q18 : (rows.getD (base+18) []).take 6=late18 e.val
  q19 : (rows.getD (base+19) []).take 6=late19 e.val f.val
  q20 : (rows.getD (base+20) []).take 6=late20 e.val f.val g.val
  q21 : (rows.getD (base+21) []).take 5=late21 e.val f.val g.val h.val
  trace : ThirteenRows e.val f.val g.val h.val
  tail : TailActualProfile rows base t i j k l
  e_one : e.val=1
  complement : i.val+g.val=1
  k_one : k.val=1
  q21_literal : (rows.getD (base+21) []).take 5=[9,5,13,7,7+g.val]
  q22_literal : (rows.getD (base+22) []).take 5=[18,11,6,15,15+g.val]
  q23_literal : (rows.getD (base+23) []).take 5=[16,11,8,12,12+g.val]
  q24_literal : (rows.getD (base+24) []).take 5=[14,3,18,5,6+2*g.val]
  q25_literal : (rows.getD (base+25) []).take 4=[8,12,14,11+2*g.val]

private theorem thirteen_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (e : Fin 2)
    (ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,13])
    (prior : Terminal21ThirteenLowFourth.ActualReducedRows rows base) :
    ∃ f g h : Fin 2, ∃ t : Fin 19, ∃ i j k l : Fin 2,
      ThirteenActualProfile rows base e f g h t i j k l := by
  obtain ⟨e',ea,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 6 (by decide) hw 6 (by decide)
  have ecut' : e'.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6 := ea
  have esame : e'.val=e.val := ecut'.trans ecut.symm
  have q18 : (rows.getD (base+18) []).take 6=late18 e.val := by
    change (rows.getD (base+18) []).take 6=
      (step 17 ((rows.getD (base+17) []).take 6) e'.val).take 6 at e17
    simpa only [q17,esame,late18] using e17
  obtain ⟨f,fa,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 6 (by decide) hw 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6 := fa
  have q19 : (rows.getD (base+19) []).take 6=late19 e.val f.val := by
    change (rows.getD (base+19) []).take 6=
      (step 18 ((rows.getD (base+18) []).take 6) f.val).take 6 at e18
    simpa only [q18,late19] using e18
  obtain ⟨g,ga,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 6 (by decide) hw 6 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6 := ga
  have q20 : (rows.getD (base+20) []).take 6=late20 e.val f.val g.val := by
    change (rows.getD (base+20) []).take 6=
      (step 19 ((rows.getD (base+19) []).take 6) g.val).take 6 at e19
    simpa only [q19,late20] using e19
  obtain ⟨h,ha,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6 := ha
  have q21 : (rows.getD (base+21) []).take 5=late21 e.val f.val g.val h.val := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) h.val).take 5 at e20
    simpa only [q20,late21] using e20
  have checked := thirteen_trace e f g h
  have q21full : (rows.getD (base+21) []).take 5=[9,5,13,7,5+2*e.val+g.val] :=
    q21.trans checked.2.2.2
  have q21four : (rows.getD (base+21) []).take 4=[9,5,13,7] := by
    have cropped := congrArg (List.take 4) q21full
    simpa only [List.take_take] using cropped
  obtain ⟨t,i,j,k,l,tail⟩ := seventh_tail_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) q21four prior
  have value21 : (rows.getD (base+21) []).getD 4 0=5+2*e.val+g.val :=
    take_value _ _ 5 4 (by decide) q21full
  have tvalue : t.val=5+2*e.val+g.val := tail.tval.trans value21
  have selected : Terminal17FifteenFuture.TailSelected 1
      (5+2*e.val+g.val) i.val j.val k.val l.val := by
    simpa only [tvalue] using tail.selection
  have safe : 5+2*e.val+g.val=8 → i.val=0 := by
    intro ht
    exact tail.eight_zero (tvalue.trans ht)
  have small := thirteen_select e.val g.val i.val j.val k.val l.val
    (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ g.isLt) selected safe
  have tshort : t.val=7+g.val := by omega
  have literal21 : (rows.getD (base+21) []).take 5=[9,5,13,7,7+g.val] := by
    simpa only [tshort] using tail.q21
  have literal := thirteen_tail e g i j k l t small.1 small.2.1 small.2.2 tvalue
  exact ⟨f,g,h,t,i,j,k,l,q17,ecut,fcut,gcut,hcut,q18,q19,q20,q21,checked,tail,
    small.1,small.2.1,small.2.2,literal21,tail.q22.trans literal.1,
    tail.q23.trans literal.2.1,tail.q24.trans literal.2.2.1,
    tail.q25.trans literal.2.2.2⟩

def TenElevenFuture (rows : List (List Nat)) (base : Nat) (i : Fin 2) (e : Fin 2) : Prop :=
  ∃ f g h : Fin 2, ∃ t : Fin 19, ∃ a b c d : Fin 2,
    Terminal17SixEightElevenTenEleven.ActualProfile rows base i e f g h t a b c d

private theorem ten_eleven_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (i : Fin 2) (e : Fin 2)
    (ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6)
    (q17 : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10+i.val]) :
    TenElevenFuture rows base i e := by
  obtain ⟨a,f,g,h,t,b,c,d,j,p⟩ :=
    Terminal17SixEightElevenTenEleven.caps_phase17_six_eight_eleven_ten_eleven_profile
      width rows hc base hb hw i q17
  have same : a=e := Fin.ext (p.acut.trans ecut.symm)
  subst a
  exact ⟨f,g,h,t,b,c,d,j,p⟩

def LaterProfile (rows : List (List Nat)) (base : Nat) (s : Nat) (e : Fin 2) : Prop :=
  (s=10 ∧ TenElevenFuture rows base 0 e) ∨
  (s=11 ∧ TenElevenFuture rows base 1 e) ∨
  (s=13 ∧ ∃ f g h : Fin 2, ∃ t : Fin 19, ∃ i j k l : Fin 2,
    ThirteenActualProfile rows base e f g h t i j k l)

private theorem low_low_cut17 (e g v z : Nat)
    (p : Terminal13SevenTenFuture.Ports 0 0 e g v z) : e=1 := by
  unfold Terminal13SevenTenFuture.Ports at p
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k11 : Fin 2) (y : Fin 19) (a b c d e : Fin 2) : Prop where
  prior_future : ∃ a0 b0 c0 d0 e0 f0 g0 h0 z0 : Fin 2,
    Terminal13SevenTenFuture.ActualProfile width rows base a0 b0 c0 d0 e0 f0 g0 h0 z0
  prior_incoming : ∃ j0 i0 : Fin 2, ∃ p0 q0 r0 : Fin 19, ∃ b0 c0 d0 : Fin 2,
    Terminal13SevenTenIncoming.ActualProfile width rows base k11 j0 i0 p0 q0 r0 y b0 c0 d0
  width_eight : 8≤width
  yval : y.val=(rows.getD (base+13) []).getD 6 0
  early : EarlyForwardProfile rows base y a b c d e
  later : LaterProfile rows base (t17 y.val a.val b.val c.val d.val) e

private theorem later_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (y : Fin 19) (a b c d e : Fin 2)
    (early : EarlyForwardProfile rows base y a b c d e)
    (prior : Terminal21ThirteenLowFourth.ActualReducedRows rows base) :
    LaterProfile rows base (t17 y.val a.val b.val c.val d.val) e := by
  have choices := source_values _ _ _ _ _ early.selected
  have q17 : (rows.getD (base+17) []).take 6=
      [10,7,6,8,11,t17 y.val a.val b.val c.val d.val] :=
    early.q17.trans early.trace.2.2.2
  rcases choices with ht | ht | ht
  · exact Or.inl ⟨ht,ten_eleven_actual width rows hc base hb
      (Nat.le_trans (by decide) hw) 0 e early.ecut
      (by simpa only [ht] using q17)⟩
  · exact Or.inr (Or.inl ⟨ht,ten_eleven_actual width rows hc base hb
      (Nat.le_trans (by decide) hw) 1 e early.ecut
      (by simpa only [ht] using q17)⟩)
  · exact Or.inr (Or.inr ⟨ht,thirteen_actual width rows hc base hb
      (Nat.le_trans (by decide) hw) e early.ecut
      (by simpa only [ht] using q17) prior⟩)

theorem caps_low11_phase13_seven_ten_low_low_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0) :
    ∃ y : Fin 19, ∃ a b c d e : Fin 2, ActualProfile width rows base k11 y a b c d e := by
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,z0,prior⟩ :=
    Terminal13SevenTenFuture.caps_low11_phase13_seven_ten_profile
      width rows hc base hb k11 hentry hfifth hsixth
  obtain ⟨j0,i0,p0,q0,r0,y,b12,c12,d12,incoming⟩ :=
    Terminal13SevenTenIncoming.caps_low11_phase13_seven_ten_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth
  have hw := incoming.width_eight
  have a_zero : a0.val=0 := prior.early.acut.trans cut13
  have c_zero : c0.val=0 := prior.early.ccut.trans cut15
  have selected : Terminal13SevenTenFuture.Ports 0 0 e0.val g0.val
      ((rows.getD (base+21) []).getD 3 0) z0.val := by
    simpa only [a_zero,c_zero] using prior.late.selected
  have e_one := low_low_cut17 _ _ _ _ selected
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 :=
    prior.late.ecut.symm.trans e_one
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have q13seven : (rows.getD (base+13) []).take 7=[8,6,6,8,7,10,y.val] := by
    rw [take_succ_getD _ 6 (by rw [ports13.1]; omega),prior.early.q13,←incoming.yval]
    rfl
  obtain ⟨a,b,c,d,e,early⟩ := early_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) y incoming.source_bounds.1 q13seven cut13 cut15 cut17
  have later := later_actual width rows hc base hb
    (Nat.le_trans (by decide) hw) y a b c d e early prior.late.reduced21
  exact ⟨y,a,b,c,d,e,⟨a0,b0,c0,d0,e0,f0,g0,h0,z0,prior⟩,
    ⟨j0,i0,p0,q0,r0,b12,c12,d12,incoming⟩,hw,incoming.yval,early,later⟩

theorem caps_low11_phase13_seven_ten_low_low_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10) :
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∧
     highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0) →
    (rows.getD (base+17) []).getD 5 0=10 ∨
    (rows.getD (base+17) []).getD 5 0=11 ∨
    (rows.getD (base+17) []).getD 5 0=13 := by
  intro cuts
  obtain ⟨y,a,b,c,d,e,p⟩ := caps_low11_phase13_seven_ten_low_low_profile
    width rows hc base hb k11 hentry hfifth hsixth cuts.1 cuts.2
  have value17 : (rows.getD (base+17) []).getD 5 0=t17 y.val a.val b.val c.val d.val :=
    take_value _ _ 6 5 (by decide) (p.early.q17.trans p.early.trace.2.2.2)
  simpa only [value17] using source_values _ _ _ _ _ p.early.selected

theorem caps_low11_phase13_seven_ten_thirteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ∃ y : Fin 19, ∃ a b c d e f g h : Fin 2, ∃ t : Fin 19, ∃ i j k l : Fin 2,
      ActualProfile width rows base k11 y a b c d e ∧
      ThirteenActualProfile rows base e f g h t i j k l := by
  obtain ⟨y,a,b,c,d,e,p⟩ := caps_low11_phase13_seven_ten_low_low_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15
  have value17 : (rows.getD (base+17) []).getD 5 0=t17 y.val a.val b.val c.val d.val :=
    take_value _ _ 6 5 (by decide) (p.early.q17.trans p.early.trace.2.2.2)
  have ht : t17 y.val a.val b.val c.val d.val=13 := value17.symm.trans sixth17
  rcases p.later with route | route | route
  · exact False.elim ((by decide : (10 : Nat)≠13) (route.1.symm.trans ht))
  · exact False.elim ((by decide : (11 : Nat)≠13) (route.1.symm.trans ht))
  · obtain ⟨f,g,h,t,i,j,k,l,late⟩ := route.2
    exact ⟨y,a,b,c,d,e,f,g,h,t,i,j,k,l,p,late⟩

theorem caps_low11_phase13_seven_ten_thirteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    (rows.getD (base+13) []).getD 6 0=8 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5+
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1 ∧
    (rows.getD (base+21) []).take 5=
      [9,5,13,7,7+highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6] ∧
    (rows.getD (base+25) []).take 4=
      [8,12,14,11+2*highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6] := by
  obtain ⟨y,a,b,c,d,e,f,g,h,t,i,j,k,l,p,late⟩ := caps_low11_phase13_seven_ten_thirteen_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  have value17 : (rows.getD (base+17) []).getD 5 0=t17 y.val a.val b.val c.val d.val :=
    take_value _ _ 6 5 (by decide) (p.early.q17.trans p.early.trace.2.2.2)
  have source13 := p.early.thirteen_source (value17.symm.trans sixth17)
  refine ⟨p.yval.symm.trans source13.1,p.early.acut.symm.trans source13.2.1,
    p.early.ccut.symm.trans source13.2.2,?_,?_,?_,?_,?_⟩
  · exact late.ecut.symm.trans late.e_one
  · simpa only [late.tail.icut,late.gcut] using late.complement
  · exact late.tail.kcut.symm.trans late.k_one
  · simpa only [late.gcut] using late.q21_literal
  · simpa only [late.gcut] using late.q25_literal

#print axioms caps_low11_phase13_seven_ten_low_low_profile
#print axioms caps_low11_phase13_seven_ten_low_low_values
#print axioms caps_low11_phase13_seven_ten_thirteen_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_ports
end W20ScalarT240.Terminal13SevenTenLowLow
