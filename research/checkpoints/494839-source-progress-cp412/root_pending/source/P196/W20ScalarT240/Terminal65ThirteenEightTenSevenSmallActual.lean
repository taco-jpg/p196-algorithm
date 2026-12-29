import Lean
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenSmallAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenHighActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSevenSmall
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenSmallEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196SevenSmallEdge
elab "p196SevenSmallForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196SevenSmallForward
elab "p196SevenSmallCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_cut := p196SevenSmallCut
elab "p196SevenSmallValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196SevenSmallValue
elab "p196SevenSmallTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196SevenSmallTakeSucc

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m n l z v : Nat) (b c d A B C D : Fin 2) : Prop where
  prior : Terminal65ThirteenEightTenFifth.ActualProfile rows base 7 1 b c d
  width_six : 6≤width
  upper65 : m≤12
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,10,7,m]
  q66 : (rows.getD (base+66) []).take 6=[11,6,18,0,16,n]
  q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,7,l]
  q68 : (rows.getD (base+68) []).take 6=[3,18,10,9,15+c.val,z]
  q69four : (rows.getD (base+69) []).take 4=[12,10,1,6+c.val]
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,6+c.val,v]
  vval : v=(rows.getD (base+69) []).getD 4 0
  Acut : A.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  Bcut : B.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6
  Ccut : C.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6
  Dcut : D.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6
  cut65 : (m+A.val)/10=1
  cut67 : c.val=(l+C.val)/10
  image66 : n=m%10+(m+A.val)%10
  image67 : l=(n+1)%10+(16+(n+B.val)/10)%10
  image68 : z=l%10+(l+C.val)%10
  image69 : v=(z+1)%10+(15+c.val+(z+D.val)/10)%10
  selected : (c.val=0 ∧ 9≤v ∧ v≤15) ∨ (c.val=1 ∧ 6≤v ∧ v≤12)

theorem caps_phase65_thirteen_eight_ten_seven_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7])
    (upper : (rows.getD (base+65) []).getD 5 0≤12) :
    ∃ m n l z v : Nat, ∃ b c d A B C D : Fin 2,
      ActualProfile width rows base m n l z v b c d A B C D := by
  obtain ⟨b,c,d,prior⟩ :=
    Terminal65ThirteenEightTenSevenHigh.caps_phase65_thirteen_eight_ten_seven_high_profile
      width rows hc base hb entry
  have literal := seven_rows b c d
  have small66 : (rows.getD (base+66) []).take 5=[11,6,18,0,16] :=
    prior.q66.trans literal.1
  have small67 : (rows.getD (base+67) []).take 5=[11,8,15,9,7] :=
    prior.q67.trans literal.2.1
  have small68 : (rows.getD (base+68) []).take 5=[3,18,10,9,15+c.val] :=
    prior.q68.trans literal.2.2.1
  have q69four : (rows.getD (base+69) []).take 4=[12,10,1,6+c.val] :=
    prior.q69.trans literal.2.2.2
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  let m := (rows.getD (base+65) []).getD 5 0
  have q65 : (rows.getD (base+65) []).take 6=[5,13,8,10,7,m] := by
    calc
      _=(rows.getD (base+65) []).take 5 ++ [m] :=
        take_succ_getD _ 5 (by rw [ports65.1]; omega)
      _=[5,13,8,10,7,m] := congrArg (fun q : List Nat => q ++ [m]) entry
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  let n := (rows.getD (base+66) []).getD 5 0
  have q66 : (rows.getD (base+66) []).take 6=[11,6,18,0,16,n] := by
    calc
      _=(rows.getD (base+66) []).take 5 ++ [n] :=
        take_succ_getD _ 5 (by rw [ports66.1]; omega)
      _=[11,6,18,0,16,n] := congrArg (fun q : List Nat => q ++ [n]) small66
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  let l := (rows.getD (base+67) []).getD 5 0
  have q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,7,l] := by
    calc
      _=(rows.getD (base+67) []).take 5 ++ [l] :=
        take_succ_getD _ 5 (by rw [ports67.1]; omega)
      _=[11,8,15,9,7,l] := congrArg (fun q : List Nat => q ++ [l]) small67
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc (base+68) (by omega))
  let z := (rows.getD (base+68) []).getD 5 0
  have q68 : (rows.getD (base+68) []).take 6=[3,18,10,9,15+c.val,z] := by
    calc
      _=(rows.getD (base+68) []).take 5 ++ [z] :=
        take_succ_getD _ 5 (by rw [ports68.1]; omega)
      _=[3,18,10,9,15+c.val,z] := congrArg (fun q : List Nat => q ++ [z]) small68
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let v := (rows.getD (base+69) []).getD 4 0
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,6+c.val,v] := by
    calc
      _=(rows.getD (base+69) []).take 4 ++ [v] :=
        take_succ_getD _ 4 (by rw [ports69.1]; omega)
      _=[12,10,1,6+c.val,v] := congrArg (fun q : List Nat => q ++ [v]) q69four
  obtain ⟨A,Acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+66) []).take 6=
    (step 65 ((rows.getD (base+65) []).take 6) A.val).take 6 at out65
  have model66 : (rows.getD (base+66) []).take 6=
      (step 65 [5,13,8,10,7,m] A.val).take 6 := by
    simpa only [q65] using out65
  have image66 : n=m%10+(m+A.val)%10 :=
    (take_value _ _ 6 5 (by decide) model66).trans (sixth66_image m A.val)
  obtain ⟨B,Bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+67) []).take 6=
    (step 66 ((rows.getD (base+66) []).take 6) B.val).take 6 at out66
  have model67 : (rows.getD (base+67) []).take 6=
      (step 66 [11,6,18,0,16,n] B.val).take 6 := by
    simpa only [q66] using out66
  have image67 : l=(n+1)%10+(16+(n+B.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) model67).trans (sixth67_image n B.val)
  obtain ⟨C,Ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+68) []).take 6=
    (step 67 ((rows.getD (base+67) []).take 6) C.val).take 6 at out67
  have model68 : (rows.getD (base+68) []).take 6=
      (step 67 [11,8,15,9,7,l] C.val).take 6 := by
    simpa only [q67] using out67
  have image68 : z=l%10+(l+C.val)%10 :=
    (take_value _ _ 6 5 (by decide) model68).trans (sixth68_image l C.val)
  obtain ⟨D,Dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+69) []).take 5=
    (step 68 ((rows.getD (base+68) []).take 6) D.val).take 5 at out68
  have model69 : (rows.getD (base+69) []).take 5=
      (step 68 [3,18,10,9,15+c.val,z] D.val).take 5 := by
    simpa only [q68] using out68
  have low68 : (15+c.val+1)/10=1 := by
    have bound := c.isLt
    omega
  have image69 : v=(z+1)%10+(15+c.val+(z+D.val)/10)%10 := by
    have exactImage := (take_value _ _ 5 4 (by decide) model69).trans
      (fifth69_image c.val z D.val)
    simpa only [low68] using exactImage
  have raw65 := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65 A Acut
  have cut65 : (m+A.val)/10=1 := raw65.symm.trans prior.acut.symm
  have raw67 := actual_cut width rows hc (base+67) (by omega) 5 hw6 _ q67 C Ccut
  have cut67 : c.val=(l+C.val)/10 := prior.ccut.trans raw67
  have selected := bounded_ports m n l z v A.val B.val C.val D.val c.val
    upper (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    cut65 image66 image67 cut67 image68 image69
  exact ⟨m,n,l,z,v,b,c,d,A,B,C,D,{
    prior := prior,
    width_six := hw6,
    upper65 := upper,
    q65 := q65,
    q66 := q66,
    q67 := q67,
    q68 := q68,
    q69four := q69four,
    q69 := q69,
    vval := rfl,
    Acut := Acut,
    Bcut := Bcut,
    Ccut := Ccut,
    Dcut := Dcut,
    cut65 := cut65,
    cut67 := cut67,
    image66 := image66,
    image67 := image67,
    image68 := image68,
    image69 := image69,
    selected := selected }⟩

theorem caps_phase65_thirteen_eight_ten_seven_small_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,7])
    (upper : (rows.getD (base+65) []).getD 5 0≤12) :
    ((rows.getD (base+69) []).take 4=[12,10,1,6] ∧
      9≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤15) ∨
    ((rows.getD (base+69) []).take 4=[12,10,1,7] ∧
      6≤(rows.getD (base+69) []).getD 4 0 ∧
      (rows.getD (base+69) []).getD 4 0≤12) := by
  obtain ⟨m,n,l,z,v,b,c,d,A,B,C,D,p⟩ :=
    caps_phase65_thirteen_eight_ten_seven_small_profile width rows hc base hb hw6 entry upper
  rcases p.selected with h | h
  · left
    refine ⟨?_,?_,?_⟩
    · simpa only [h.1,Nat.add_zero] using p.q69four
    · rw [←p.vval]; exact h.2.1
    · rw [←p.vval]; exact h.2.2
  · right
    refine ⟨?_,?_,?_⟩
    · simpa only [h.1] using p.q69four
    · rw [←p.vval]; exact h.2.1
    · rw [←p.vval]; exact h.2.2

#print axioms caps_phase65_thirteen_eight_ten_seven_small_profile
#print axioms caps_phase65_thirteen_eight_ten_seven_small_future69
end W20ScalarT240.Terminal65ThirteenEightTenSevenSmall
