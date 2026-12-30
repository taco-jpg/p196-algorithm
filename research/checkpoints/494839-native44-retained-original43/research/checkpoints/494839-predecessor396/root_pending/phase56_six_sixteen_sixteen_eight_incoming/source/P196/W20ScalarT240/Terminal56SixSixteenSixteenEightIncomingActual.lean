import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightIncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightFutureActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196EightIncomingEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
elab "p196EightIncomingForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196EightIncomingTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
elab "p196EightIncomingExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
elab "p196EightIncomingCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
elab "p196EightIncomingShifted" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.shifted_cell)
elab "p196EightIncomingGetDBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual
    `W20ScalarT240.Terminal56SixSixteenSixteenSeventh.getD_bound)
private abbrev getD_bound := p196EightIncomingGetDBound
private abbrev actual_edge := p196EightIncomingEdge
private abbrev actual_forward := p196EightIncomingForward
private abbrev take_value := p196EightIncomingTakeValue
private abbrev take_succ_getD := p196EightIncomingExtend
private abbrev actual_cut := p196EightIncomingCut
private abbrev shifted_cell := p196EightIncomingShifted

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f : Fin 2) : Prop where
  prior : ∃ F G H : Fin 2,
    Terminal56SixSixteenSixteenEightFuture.ActualProfile width rows base F G H
  q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,8,8,5]
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,16,16,11]
  q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,14,9]
  q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,9,9,9]
  q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,7,9,9]
  q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,15,9,9]
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  aone : a.val=1
  czero : c.val=0
  dzero : d.val=0
  eone : e.val=1
  image61 : (rows.getD (base+61) []).take 6=
    (step 60 [11,14,10,7,15,9,9] f.val).take 6
  pair61 : ((rows.getD (base+61) []).getD 4 0,
    (rows.getD (base+61) []).getD 5 0)∈[(5,9),(6,0)]

theorem caps_phase56_six_sixteen_sixteen_eight_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ a b c d e f : Fin 2, ActualProfile width rows base a b c d e f := by
  obtain ⟨F,G,H,future⟩ :=
    Terminal56SixSixteenSixteenEightFuture.caps_phase56_six_sixteen_sixteen_eight_future_profile
      width rows hc base hb h56 h16 hSixteen hEight
  obtain ⟨j,x,y,u,t,p,s,k,a0,b0,c0,A,B,C,D,E,history⟩ := future.prior
  have pEight : p.val=8 :=
    history.columns.boundary.incoming.pval.trans hEight
  have selected :
      Terminal56SixSixteenSixteenSeventh.OuterEleven y.val A.val b0.val t.val p.val C.val ∨
      Terminal56SixSixteenSixteenSeventh.OuterSixteen y.val A.val b0.val t.val p.val C.val ∨
      Terminal56SixSixteenSixteenSeventh.Middle y.val A.val b0.val t.val p.val C.val := by
    rcases history.selected with first | second
    · rcases first.2 with left | right
      · exact Or.inl left.2
      · exact Or.inr (Or.inl right.2)
    · exact Or.inr (Or.inr second.2.2.1)
  have tCases := selected_seventh54 y.val A.val b0.val t.val p.val C.val
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ b0.isLt) selected pEight
  have highLower := previous_high_lower t.val B.val tCases
    (Nat.le_of_lt_succ B.isLt)
  have hw8 : 8≤width := future.width_eight
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  have edge54 := actual_edge width rows hc (base+54) (by omega)
  have next54 : (base+54+1)%240=base+55 := by omega
  rw [next54] at edge54
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have eighth55 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    7 (by decide) (by omega)
  have highDigit54 : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 6=(t.val+B.val)%10 := by
    rw [highDigitAt_eq _ _ 6 (by rw [ports54.1]; omega),
      ←history.columns.tval,←history.columns.Bcut]
  have lower55 : 4≤(rows.getD (base+55) []).getD 7 0 := by
    rw [eighth55]
    change 4≤lowDigitAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 7+
      highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6
    rw [highDigit54]
    omega
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (by omega))
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (by omega))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (by omega))
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc (base+60) (by omega))
  let X : Fin 19 := ⟨(rows.getD (base+55) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports55.2.2.1)⟩
  let Y : Fin 19 := ⟨(rows.getD (base+56) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports56.2.2.1)⟩
  let Z : Fin 19 := ⟨(rows.getD (base+57) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports57.2.2.1)⟩
  let U : Fin 19 := ⟨(rows.getD (base+58) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports58.2.2.1)⟩
  let V : Fin 19 := ⟨(rows.getD (base+59) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports59.2.2.1)⟩
  let W : Fin 19 := ⟨(rows.getD (base+60) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports60.2.2.1)⟩
  have q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,8,8,X.val] := by
    rw [take_succ_getD _ 7 (by rw [ports55.1]; omega),future.q55]
    rfl
  have q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,16,16,Y.val] := by
    rw [take_succ_getD _ 7 (by rw [ports56.1]; omega),future.q56]
    rfl
  have q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,14,Z.val] := by
    rw [take_succ_getD _ 6 (by rw [ports57.1]; omega),future.q57]
    rfl
  have q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,9,9,U.val] := by
    rw [take_succ_getD _ 6 (by rw [ports58.1]; omega),future.q58]
    rfl
  have q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,7,9,V.val] := by
    rw [take_succ_getD _ 6 (by rw [ports59.1]; omega),future.q59]
    rfl
  have q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,15,9,W.val] := by
    rw [take_succ_getD _ 6 (by rw [ports60.1]; omega),future.q60]
    rfl
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+56) []).take 8=
    (step 55 ((rows.getD (base+55) []).take 8) a.val).take 8 at out55
  rw [q55] at out55
  have image55 : Y.val=X.val%10+(X.val+a.val)%10 :=
    (take_value _ _ 8 7 (by decide) out55).trans (coordinate55 X.val a.val)
  have rec55 := actual_cut width rows hc (base+55) (by omega) 7 hw8 _ q55 a acut
  change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=
    (X.val+a.val)/10 at rec55
  have gate55 : (X.val+a.val)/10=0 := rec55.symm.trans future.cut55_seven
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+57) []).take 7=
    (step 56 ((rows.getD (base+56) []).take 8) b.val).take 7 at out56
  rw [q56] at out56
  have image56 : Z.val=(Y.val+1)%10+(16+(Y.val+b.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) out56).trans (coordinate56 Y.val b.val)
  obtain ⟨c,ccut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+58) []).take 7=
    (step 57 ((rows.getD (base+57) []).take 7) c.val).take 7 at out57
  rw [q57] at out57
  have image57 : U.val=(Z.val+1)%10+(Z.val+c.val)%10 :=
    (take_value _ _ 7 6 (by decide) out57).trans (coordinate57 Z.val c.val)
  have rec57 := actual_cut width rows hc (base+57) (by omega) 6 hw7 _ q57 c ccut
  change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=
    (Z.val+c.val)/10 at rec57
  have gate57 : (Z.val+c.val)/10=0 := rec57.symm.trans future.cut57_six
  obtain ⟨d,dcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+59) []).take 7=
    (step 58 ((rows.getD (base+58) []).take 7) d.val).take 7 at out58
  rw [q58] at out58
  have image58 : V.val=(U.val+1)%10+(9+(U.val+d.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) out58).trans (coordinate58 U.val d.val)
  have rec58 := actual_cut width rows hc (base+58) (by omega) 6 hw7 _ q58 d dcut
  change highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=
    (U.val+d.val)/10 at rec58
  have gate58 : (U.val+d.val)/10=0 :=
    rec58.symm.trans (future.Fcut.symm.trans future.Fzero)
  have zLower := seventh57_lower Y.val b.val Z.val
    (Nat.le_of_lt_succ Y.isLt) (Nat.le_of_lt_succ b.isLt) image56
  have chosen := two_zero_cuts Z.val c.val U.val d.val zLower
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) gate57 image57 gate58
  have chosenX := source55_eighth_five X.val a.val Y.val b.val lower55
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ Y.isLt) gate55 image55
    (by simpa only [chosen.1] using image56)
  have vNine : V.val=9 := by
    simpa only [chosen.2.2.1,chosen.2.2.2] using image58
  obtain ⟨e,ecut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+60) []).take 7=
    (step 59 ((rows.getD (base+59) []).take 7) e.val).take 7 at out59
  rw [q59] at out59
  have image59 : W.val=V.val%10+(V.val+e.val)%10 :=
    (take_value _ _ 7 6 (by decide) out59).trans (coordinate59 V.val e.val)
  have rec59 := actual_cut width rows hc (base+59) (by omega) 6 hw7 _ q59 e ecut
  change highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=
    (V.val+e.val)/10 at rec59
  have gate59 : (V.val+e.val)/10=1 :=
    rec59.symm.trans (future.Gcut.symm.trans future.Gone)
  have eOne : e.val=1 := by
    have bound := e.isLt
    rw [vNine] at gate59
    omega
  have wNine : W.val=9 := by simpa only [vNine,eOne] using image59
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+61) []).take 6=
    (step 60 ((rows.getD (base+60) []).take 7) f.val).take 6 at out60
  rw [q60] at out60
  have value61six : (rows.getD (base+61) []).getD 5 0=
      (9+1)%10+(9+(9+f.val)/10)%10 := by
    have cell := (take_value _ _ 6 5 (by decide) out60).trans (coordinate60 W.val f.val)
    simpa only [wNine] using cell
  have rec60 := actual_cut width rows hc (base+60) (by omega) 6 hw7 _ q60 f fcut
  change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=
    (W.val+f.val)/10 at rec60
  have hLink : H.val=(9+f.val)/10 := by
    simpa only [wNine] using future.Hcut.trans rec60
  have value61five : (rows.getD (base+61) []).getD 4 0=5+(9+f.val)/10 := by
    have cell : (rows.getD (base+61) []).getD 4 0=5+H.val :=
      take_value _ _ 5 4 (by decide) future.q61
    simpa only [hLink] using cell
  refine ⟨a,b,c,d,e,f,{
    prior := ⟨F,G,H,future⟩
    q55 := ?_
    q56 := ?_
    q57 := ?_
    q58 := ?_
    q59 := ?_
    q60 := ?_
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    aone := chosenX.2.1
    czero := chosen.2.1
    dzero := chosen.2.2.2
    eone := eOne
    image61 := ?_
    pair61 := ?_ }⟩
  · simpa only [chosenX.1] using q55
  · simpa only [chosenX.2.2] using q56
  · simpa only [chosen.1] using q57
  · simpa only [chosen.2.2.1] using q58
  · simpa only [vNine] using q59
  · simpa only [wNine] using q60
  · simpa only [wNine] using out60
  · rw [value61five,value61six]
    exact last_pair f

theorem caps_phase56_six_sixteen_sixteen_eight_incoming_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    (rows.getD (base+55) []).getD 7 0=5 ∧
    (rows.getD (base+56) []).getD 7 0=11 ∧
    ((rows.getD (base+61) []).getD 4 0,
      (rows.getD (base+61) []).getD 5 0)∈[(5,9),(6,0)] := by
  obtain ⟨a,b,c,d,e,f,p⟩ := caps_phase56_six_sixteen_sixteen_eight_incoming_profile
    width rows hc base hb h56 h16 hSixteen hEight
  exact ⟨take_value _ _ 8 7 (by decide) p.q55,
    take_value _ _ 8 7 (by decide) p.q56,p.pair61⟩

#print axioms caps_phase56_six_sixteen_sixteen_eight_incoming_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_incoming_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightIncoming
