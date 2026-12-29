import Lean
import P196.W20ScalarT240.Terminal65SeventeenSixteenAlgebra
import P196.W20ScalarT240.Terminal65SeventeenFourthActual

namespace W20ScalarT240.Terminal65SeventeenSixteen
open ColumnNormalization Terminal65SeventeenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196Sixteen65Transport" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.actual_transport)
private abbrev actual_transport := p196Sixteen65Transport

elab "p196Sixteen65Cut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.actual_cut)
private abbrev actual_cut := p196Sixteen65Cut

elab "p196Sixteen65Value" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.take_value)
private abbrev take_value := p196Sixteen65Value

elab "p196Sixteen65PhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal65SeventeenFourthActual
    `W20ScalarT240.Terminal65SeventeenFourth.phase_lt)
private abbrev phase_lt := p196Sixteen65PhaseLt

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  trace : ActualTrace rows base 16 w a b c d
  later69 : ∃ u : Fin 2, ∃ v : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Third.ActualProfile rows base u v E F G H
  selected : Source w.val a.val c.val ((row69 16 w a b c d).getD 2 0)
  cut69two : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=0

theorem caps_phase65_seventeen_sixteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,16]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ := actual_transport width rows hc base hb 16 hentry
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have hy : y.val=17 := prior.second65_eq.trans (take_value _ _ 3 1 (by decide) hentry)
  have hv : v.val=16 := prior.third65_eq.trans (take_value _ _ 3 2 (by decide) hentry)
  have selected := selected_sixteen _ _ _ _ _ _ prior.selection hy hv
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=0 :=
    rec65.symm.trans (prior.carry65_eq.symm.trans selected.1)
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ p.q67 c p.ccut
  have last : ((row67 16 w a b).getD 3 0+c.val)/10=1 :=
    rec67.symm.trans (prior.carry67_eq.symm.trans selected.2.1)
  obtain ⟨u,k,E,F,G,H,later⟩ := Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have pair : 10+4*u.val=10 :=
    (take_value _ _ 3 1 (by decide) later.q69).symm.trans selected.2.2
  have mode : u.val=0 := by omega
  have formula := later.selected.1
  rw [mode,later.zval,take_value _ _ 3 2 (by decide) p.q69] at formula
  have future : (row69 16 w a b c d).getD 2 0∈[1,3,5,7] := by
    have eb := E.isLt
    have gb := G.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have image := certificate w a b c d first last future
  exact ⟨w,a,b,c,d,{
    trace := p
    later69 := ⟨u,k,E,F,G,H,later⟩
    selected := image
    cut69two := later.ucut.symm.trans mode }⟩

theorem caps_phase65_third_sixteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+65) []).getD 2 0=16) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  obtain ⟨y,z,A,B,C,D,p⟩ := Terminal65Third.caps_phase65_third_profile
    width rows hc base hb
  have hz : z.val=16 := p.third65_eq.trans hthird
  have selected := p.selection
  rw [hz] at selected
  have hy := selected_second _ _ _ _ _ selected
  have entry := p.prefix65
  rw [hy,hz] at entry
  exact caps_phase65_seventeen_sixteen_profile width rows hc base hb entry

theorem caps_phase65_third_sixteen_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+65) []).getD 2 0=16) :
    (rows.getD (base+65) []).getD 3 0∈[2,3,6,7,8] := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_third_sixteen_profile width rows hc base hb hthird
  have values := selected_values w.val a.val c.val _ p.selected
  simpa only [p.trace.wval] using values

theorem caps_phase65_sixteen_eight_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+65) []).getD 2 0=16)
    (hfourth : (rows.getD (base+65) []).getD 3 0=8) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=1 ∧
    (rows.getD (base+69) []).getD 2 0=7 := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_third_sixteen_profile width rows hc base hb hthird
  have hw : w.val=8 := p.trace.wval.trans hfourth
  have selected := selected_eight _ _ _ _ p.selected hw
  exact ⟨p.trace.acut.symm.trans selected.1,
    p.trace.ccut.symm.trans selected.2.1,
    (take_value _ _ 3 2 (by decide) p.trace.q69).trans selected.2.2⟩

#print axioms caps_phase65_seventeen_sixteen_profile
#print axioms caps_phase65_third_sixteen_profile
#print axioms caps_phase65_third_sixteen_fourth_values
#print axioms caps_phase65_sixteen_eight_ports
end W20ScalarT240.Terminal65SeventeenSixteen
