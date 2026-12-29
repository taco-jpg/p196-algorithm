import P196.W20ScalarT240.Terminal69OneZeroSmallAlgebra
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73FourteenClosedActual

namespace W20ScalarT240.Terminal69OneZeroSmall
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196OneZeroSmallEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_edge)
elab "p196OneZeroSmallForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.actual_forward)
elab "p196OneZeroSmallTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_value)
elab "p196OneZeroSmallExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal69ThirdActual
    `W20ScalarT240.Terminal69Third.take_succ_getD)
private abbrev actual_edge := p196OneZeroSmallEdge
private abbrev actual_forward := p196OneZeroSmallForward
private abbrev take_value := p196OneZeroSmallTakeValue
private abbrev take_succ_getD := p196OneZeroSmallExtend

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 9) (a b c d : Fin 2) : Prop where
  prior : ∃ v : Fin 19, ∃ A B C D : Fin 2,
    Terminal69OneFourth.ActualProfile rows base v A B C D
  wval : w.val=(rows.getD (base+69) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,w.val]
  q70 : (rows.getD (base+70) []).take 5=row70 w a
  q71 : (rows.getD (base+71) []).take 5=row71 w a b
  q72 : (rows.getD (base+72) []).take 5=row72 w a b c
  q73 : (rows.getD (base+73) []).take 4=row73 w a b c d
  fifth69 : w.val=4
  cut69_five : a.val=1
  literal70 : (rows.getD (base+70) []).take 5=[5,1,3,0,9]
  literal71 : (rows.getD (base+71) []).take 5=[13,6,4,3,9+b.val]
  ports : (b.val=0 ∧ c.val=1) ∨ b.val=1
  head73 : (rows.getD (base+73) []).take 3=[11,12,15]
  fourth73 : (rows.getD (base+73) []).getD 3 0∈[7,8,16,17]

theorem caps_phase69_one_zero_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,0])
    (small : (rows.getD (base+69) []).getD 4 0≤8) :
    ∃ w : Fin 9, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have head69 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) entry
  obtain ⟨v,A,B,C,D,prior⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb head69
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let w : Fin 9 :=
    ⟨(rows.getD (base+69) []).getD 4 0,Nat.lt_succ_of_le small⟩
  have wval : w.val=(rows.getD (base+69) []).getD 4 0 := rfl
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,w.val] := by
    rw [take_succ_getD _ 4 (by rw [ports69.1]; omega),entry]
    rfl
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+70) []).take 5=
    (step 69 ((rows.getD (base+69) []).take 5) a.val).take 5 at out69
  rw [q69] at out69
  have q70 : (rows.getD (base+70) []).take 5=row70 w a := out69
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+71) []).take 5=
    (step 70 ((rows.getD (base+70) []).take 5) b.val).take 5 at out70
  rw [q70] at out70
  have q71 : (rows.getD (base+71) []).take 5=row71 w a b := out70
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 5 (by decide) hw5 5 (by decide)
  change (rows.getD (base+72) []).take 5=
    (step 71 ((rows.getD (base+71) []).take 5) c.val).take 5 at out71
  rw [q71] at out71
  have q72 : (rows.getD (base+72) []).take 5=row72 w a b c := out71
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 5 (by decide) hw5 4 (by decide)
  change (rows.getD (base+73) []).take 4=
    (step 72 ((rows.getD (base+72) []).take 5) d.val).take 4 at out72
  rw [q72] at out72
  have q73 : (rows.getD (base+73) []).take 4=row73 w a b c d := out72
  have noFourteen : (row73 w a b c d).getD 2 0≠14 := by
    intro bad
    exact Terminal73FourteenClosed.caps_phase73_third_ne_fourteen width rows hc base hb
      ((take_value _ _ 4 2 (by decide) q73).trans bad)
  obtain ⟨wf,af,r70,r71,bc,h73,f73⟩ := small_fifth w a b c d noFourteen
  have crop73 : (rows.getD (base+73) []).take 3=(row73 w a b c d).take 3 := by
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      using congrArg (List.take 3) q73
  exact ⟨w,a,b,c,d,{
    prior := ⟨v,A,B,C,D,prior⟩
    wval := wval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    fifth69 := wf
    cut69_five := af
    literal70 := q70.trans r70
    literal71 := q71.trans r71
    ports := bc
    head73 := crop73.trans h73
    fourth73 := by rw [take_value _ _ 4 3 (by decide) q73]; exact f73 }⟩

theorem caps_phase69_one_zero_small_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 4=[12,10,1,0])
    (small : (rows.getD (base+69) []).getD 4 0≤8) :
    (rows.getD (base+69) []).getD 4 0=4 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1 ∧
    (rows.getD (base+73) []).take 3=[11,12,15] ∧
    (rows.getD (base+73) []).getD 3 0∈[7,8,16,17] := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase69_one_zero_small_profile width rows hc base hb entry small
  exact ⟨p.wval.symm.trans p.fifth69,p.acut.symm.trans p.cut69_five,p.head73,p.fourth73⟩

#print axioms caps_phase69_one_zero_small_profile
#print axioms caps_phase69_one_zero_small_values
end W20ScalarT240.Terminal69OneZeroSmall
