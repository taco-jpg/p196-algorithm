import Lean
import P196.W20ScalarT240.Terminal61FourteenSixZeroProfileAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal61FourteenSixZeroProfile
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196ZeroProfileEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
elab "p196ZeroProfileForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196ZeroProfileTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
elab "p196ZeroProfileCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_edge := p196ZeroProfileEdge
private abbrev actual_forward := p196ZeroProfileForward
private abbrev take_value := p196ZeroProfileTakeValue
private abbrev actual_cut := p196ZeroProfileCut

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e : Fin 2) : Prop where
  width_six : 6≤width
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,14,6,0]
  q62 : (rows.getD (base+62) []).take 6=row62 a
  q63 : (rows.getD (base+63) []).take 6=row63 a b
  q64 : (rows.getD (base+64) []).take 6=row64 a b c
  q65 : (rows.getD (base+65) []).take 5=row65 a b c d
  q66 : (rows.getD (base+66) []).take 5=row66 a b c d e
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  ecut : e.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5
  later65 : Terminal65ThirteenFourthPorts.ActualProfile rows base 8
  fourth65 : (rows.getD (base+65) []).getD 3 0=10
  cut65_four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0
  cut64_five : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=1
  selected : Joint a.val c.val ((rows.getD (base+65) []).getD 4 0)

theorem caps_phase61_fourteen_six_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 6=[7,6,8,14,6,0]) :
    ∃ a b c d e : Fin 2, ActualProfile width rows base a b c d e := by
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  have hn : Nat.min 6 width=6 := by
    simpa only [List.length_take,ports61.1,List.length_cons,List.length_nil]
      using congrArg List.length entry
  have hw6 : 6≤width := by
    calc
      6 = Nat.min 6 width := hn.symm
      _ ≤ width := Nat.min_le_right 6 width
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  have q62 : (rows.getD (base+62) []).take 6=row62 a := by
    change (rows.getD (base+62) []).take 6=
      (step 61 ((rows.getD (base+61) []).take 6) a.val).take 6 at out61
    rw [entry] at out61
    exact out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  have q63 : (rows.getD (base+63) []).take 6=row63 a b := by
    change (rows.getD (base+63) []).take 6=
      (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have q64 : (rows.getD (base+64) []).take 6=row64 a b c := by
    change (rows.getD (base+64) []).take 6=
      (step 63 ((rows.getD (base+63) []).take 6) c.val).take 6 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  have q65 : (rows.getD (base+65) []).take 5=row65 a b c d := by
    change (rows.getD (base+65) []).take 5=
      (step 64 ((rows.getD (base+64) []).take 6) d.val).take 5 at out64
    rw [q64] at out64
    exact out64
  have literal65 := q65.trans (row65_literal a b c d)
  have entry65 : (rows.getD (base+65) []).take 3=[5,13,8] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)]
      using congrArg (List.take 3) literal65
  have fourth65 : (rows.getD (base+65) []).getD 3 0=10 :=
    take_value _ _ 5 3 (by decide) literal65
  have later65 := Terminal65ThirteenFourthPorts.caps_phase65_thirteen_fourth_profile
    width rows hc base hb 8 (by decide) entry65
  have cut65four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
    have selected := later65.port
    rw [fourth65] at selected
    simpa [Terminal65ThirteenFourthPorts.Port] using selected
  obtain ⟨e,ecut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 5 (by decide) hw5 5 (by decide)
  have q66 : (rows.getD (base+66) []).take 5=row66 a b c d e := by
    change (rows.getD (base+66) []).take 5=
      (step 65 ((rows.getD (base+65) []).take 5) e.val).take 5 at out65
    rw [q65] at out65
    exact out65
  have rec65 := actual_cut width rows hc (base+65) (by omega) 4 hw5
    (row65 a b c d) q65 e ecut
  have gate : ((row65 a b c d).getD 4 0+e.val)/10=0 := rec65.symm.trans cut65four
  have picked := shared_selection a b c d e gate
  have fifth65 := take_value _ _ 5 4 (by decide) q65
  have selected : Joint a.val c.val ((rows.getD (base+65) []).getD 4 0) := by
    rw [fifth65]
    exact picked.1
  have rec64 := actual_cut width rows hc (base+64) (by omega) 5 hw6
    (row64 a b c) q64 d dcut
  rw [row64_literal a b c] at rec64
  change highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=
    (9+2*a.val+c.val+d.val)/10 at rec64
  exact ⟨a,b,c,d,e,{
    width_six := hw6
    q61 := entry
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    q66 := q66
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    later65 := later65
    fourth65 := fourth65
    cut65_four := cut65four
    cut64_five := rec64.trans picked.2
    selected := selected }⟩

theorem caps_phase61_fourteen_six_zero_joint
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 6=[7,6,8,14,6,0]) :
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6,
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6,
      (rows.getD (base+65) []).getD 4 0)∈[(0,1,6),(1,0,7),(1,1,8)] := by
  obtain ⟨a,b,c,d,e,p⟩ := caps_phase61_fourteen_six_zero_profile width rows hc base hb entry
  simpa only [Joint,p.acut,p.ccut] using p.selected

#print axioms caps_phase61_fourteen_six_zero_profile
#print axioms caps_phase61_fourteen_six_zero_joint
end W20ScalarT240.Terminal61FourteenSixZeroProfile
