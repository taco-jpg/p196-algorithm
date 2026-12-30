import Lean
import P196.W20ScalarT240.Terminal65SevenSmallNineAlgebra
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenSmallActual

namespace W20ScalarT240.Terminal65SevenSmallNine
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenSmallNineEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196SevenSmallNineEdge
elab "p196SevenSmallNineForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196SevenSmallNineForward
elab "p196SevenSmallNineCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_cut := p196SevenSmallNineCut
elab "p196SevenSmallNineValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196SevenSmallNineValue
elab "p196SevenSmallNineTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196SevenSmallNineTakeSucc

theorem profile_nine_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (m n l z v : Nat) (b c d A B C D : Fin 2)
    (prior : Terminal65ThirteenEightTenSevenSmall.ActualProfile
      width rows base m n l z v b c d A B C D)
    (entry69 : (rows.getD (base+69) []).take 4=[12,10,1,6])
    (nine69 : (rows.getD (base+69) []).getD 4 0=9) :
    (rows.getD (base+69) []).take 6=[12,10,1,6,9,12] := by
  have czero : c.val=0 := by
    have value := take_value _ _ 4 3 (by decide) prior.q69four
    have target := take_value _ _ 4 3 (by decide) entry69
    change (rows.getD (base+69) []).getD 3 0=6+c.val at value
    change (rows.getD (base+69) []).getD 3 0=6 at target
    omega
  have vnine : v=9 := prior.vval.trans nine69
  have zero67 : (l+C.val)/10=0 := prior.cut67.symm.trans czero
  have imageNine : 9=(z+1)%10+(15+(z+D.val)/10)%10 := by
    simpa only [vnine,czero,Nat.add_zero] using prior.image69
  obtain ⟨_,_,n9,Bzero,l6,Czero,z12⟩ :=
    source_ports m n l z A.val B.val C.val D.val prior.upper65
      (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
      (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
      prior.cut65 prior.image66 prior.image67 zero67 prior.image68 imageNine
  have small66 : (rows.getD (base+66) []).take 6=[11,6,18,0,16,9] := by
    simpa only [n9] using prior.q66
  have small67 : (rows.getD (base+67) []).take 6=[11,8,15,9,7,6] := by
    simpa only [l6] using prior.q67
  have small68 : (rows.getD (base+68) []).take 6=[3,18,10,9,15,12] := by
    simpa only [czero,Nat.add_zero,z12] using prior.q68
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  let r := (rows.getD (base+66) []).getD 6 0
  have wide66 : (rows.getD (base+66) []).take 7=[11,6,18,0,16,9,r] := by
    calc
      _=(rows.getD (base+66) []).take 6 ++ [r] :=
        take_succ_getD _ 6 (by rw [ports66.1]; omega)
      _=[11,6,18,0,16,9,r] := congrArg (fun q : List Nat => q ++ [r]) small66
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  let s := (rows.getD (base+67) []).getD 6 0
  have wide67 : (rows.getD (base+67) []).take 7=[11,8,15,9,7,6,s] := by
    calc
      _=(rows.getD (base+67) []).take 6 ++ [s] :=
        take_succ_getD _ 6 (by rw [ports67.1]; omega)
      _=[11,8,15,9,7,6,s] := congrArg (fun q : List Nat => q ++ [s]) small67
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc (base+68) (by omega))
  let t := (rows.getD (base+68) []).getD 6 0
  have wide68 : (rows.getD (base+68) []).take 7=[3,18,10,9,15,12,t] := by
    calc
      _=(rows.getD (base+68) []).take 6 ++ [t] :=
        take_succ_getD _ 6 (by rw [ports68.1]; omega)
      _=[3,18,10,9,15,12,t] := congrArg (fun q : List Nat => q ++ [t]) small68
  let value69 := (rows.getD (base+69) []).getD 5 0
  obtain ⟨a66,a66cut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+67) []).take 7=
    (step 66 ((rows.getD (base+66) []).take 7) a66.val).take 7 at out66
  have model67 : (rows.getD (base+67) []).take 7=
      (step 66 [11,6,18,0,16,9,r] a66.val).take 7 := by
    simpa only [wide66] using out66
  have image67 : s=(r+1)%10+(9+(r+a66.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) model67).trans (seventh67_image r a66.val)
  obtain ⟨b67,b67cut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+68) []).take 7=
    (step 67 ((rows.getD (base+67) []).take 7) b67.val).take 7 at out67
  have model68 : (rows.getD (base+68) []).take 7=
      (step 67 [11,8,15,9,7,6,s] b67.val).take 7 := by
    simpa only [wide67] using out67
  have image68 : t=s%10+(s+b67.val)%10 :=
    (take_value _ _ 7 6 (by decide) model68).trans (seventh68_image s b67.val)
  obtain ⟨d68,d68cut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+69) []).take 6=
    (step 68 ((rows.getD (base+68) []).take 7) d68.val).take 6 at out68
  have model69 : (rows.getD (base+69) []).take 6=
      (step 68 [3,18,10,9,15,12,t] d68.val).take 6 := by
    simpa only [wide68] using out68
  have image69 : value69=(t+1)%10+(12+(t+d68.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) model69).trans (sixth69_image t d68.val)
  have rec66 := actual_cut width rows hc (base+66) (by omega) 6 hw7 _ wide66 a66 a66cut
  have cut66 : (r+a66.val)/10=0 :=
    rec66.symm.trans (prior.Bcut.symm.trans Bzero)
  have rec67 := actual_cut width rows hc (base+67) (by omega) 6 hw7 _ wide67 b67 b67cut
  have cut67 : (s+b67.val)/10=0 :=
    rec67.symm.trans (prior.Ccut.symm.trans Czero)
  obtain ⟨_,_,_,_,_,twelve⟩ := next_column
    r s t value69 a66.val b67.val d68.val
    (Nat.le_of_lt_succ a66.isLt) (Nat.le_of_lt_succ b67.isLt)
    (Nat.le_of_lt_succ d68.isLt) cut66 image67 cut67 image68 image69
  have source69 : (rows.getD (base+69) []).take 5=[12,10,1,6,9] := by
    simpa only [czero,Nat.add_zero,vnine] using prior.q69
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  calc
    _=(rows.getD (base+69) []).take 5 ++ [value69] :=
      take_succ_getD _ 5 (by rw [ports69.1]; omega)
    _=[12,10,1,6,9,12] := by rw [source69,twelve]

#print axioms profile_nine_future69
end W20ScalarT240.Terminal65SevenSmallNine
