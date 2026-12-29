import Lean
import P196.W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosedAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
import P196.W20ScalarT240.Terminal69OneZeroZeroClosedActual
import P196.W20ScalarT240.Terminal69OneZeroNineClosedActual

namespace W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196EightSmallEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196EightSmallEdge
elab "p196EightSmallForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
private abbrev actual_forward := p196EightSmallForward
elab "p196EightSmallCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_cut := p196EightSmallCut
elab "p196EightSmallValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196EightSmallValue
elab "p196EightSmallTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196EightSmallTakeSucc

structure ActualProfile (rows : List (List Nat)) (base z u v : Nat)
    (a b c : Fin 2) : Prop where
  prior : Terminal65ThirteenEightTenEightHigh.ActualProfile rows base
  source_bound : z≤13
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,10,8,z]
  q66 : (rows.getD (base+66) []).take 6=[11,6,18,0,18,u]
  q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,9,v]
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6
  image65 : (rows.getD (base+66) []).take 6=
    (step 65 [5,13,8,10,8,z] a.val).take 6
  image66 : (rows.getD (base+67) []).take 6=
    (step 66 [11,6,18,0,18,u] b.val).take 6
  image67 : (rows.getD (base+68) []).take 6=
    (step 67 [11,8,15,9,9,v] c.val).take 6
  first : (z+a.val)/10=1
  third : (v+c.val)/10=0
  sixth66 : u=z%10+(z+a.val)%10
  sixth67 : v=(u+1)%10+(18+(u+b.val)/10)%10
  selected : z=9 ∨ z=10

theorem caps_phase65_thirteen_eight_ten_eight_small_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (hz : z≤13)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,10,8,z]) :
    ∃ u v : Nat, ∃ a b c : Fin 2, ActualProfile rows base z u v a b c := by
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have size := congrArg List.length entry
  simp only [List.length_take,List.length_cons,List.length_nil,ports65.1] at size
  have hw6 : 6≤width := by omega
  have entry5 : (rows.getD (base+65) []).take 5=[5,13,8,10,8] := by
    have cropped := congrArg (List.take 5) entry
    simpa only [List.take_take] using cropped
  have prior := Terminal65ThirteenEightTenEightHigh.caps_phase65_thirteen_eight_ten_eight_profile
    width rows hc base hb entry5
  obtain ⟨w,f65,f66,f67,f68,old⟩ := prior.prior
  have ew : w=(8 : Fin 19) := Fin.ext
    (old.wval.trans (take_value _ _ 5 4 (by decide) entry5))
  have ea : f65=(1 : Fin 2) := Fin.ext (old.acut.trans prior.cut65_five)
  have q66five : (rows.getD (base+66) []).take 5=[11,6,18,0,18] := by
    have h := old.q66
    rw [ew,ea] at h
    exact h
  have q67five : (rows.getD (base+67) []).take 5=[11,8,15,9,9] := by
    calc
      _=Terminal65ThirteenEightTenFifth.row67 (8 : Fin 19) (1 : Fin 2) f66 := by
        simpa only [ew,ea] using old.q67
      _=[11,8,15,9,9] :=
        Terminal65ThirteenEightTenEightHigh.eight_row67 (1 : Fin 2) f66
  let u := (rows.getD (base+66) []).getD 5 0
  let v := (rows.getD (base+67) []).getD 5 0
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  have q66 : (rows.getD (base+66) []).take 6=[11,6,18,0,18,u] := by
    calc
      _=(rows.getD (base+66) []).take 5 ++ [u] :=
        take_succ_getD _ 5 (by rw [ports66.1]; omega)
      _=[11,6,18,0,18,u] := congrArg (fun q : List Nat => q ++ [u]) q66five
  have q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,9,v] := by
    calc
      _=(rows.getD (base+67) []).take 5 ++ [v] :=
        take_succ_getD _ 5 (by rw [ports67.1]; omega)
      _=[11,8,15,9,9,v] := congrArg (fun q : List Nat => q ++ [v]) q67five
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+66) []).take 6=
    (step 65 ((rows.getD (base+65) []).take 6) a.val).take 6 at out65
  change (rows.getD (base+67) []).take 6=
    (step 66 ((rows.getD (base+66) []).take 6) b.val).take 6 at out66
  change (rows.getD (base+68) []).take 6=
    (step 67 ((rows.getD (base+67) []).take 6) c.val).take 6 at out67
  have image65 : (rows.getD (base+66) []).take 6=
      (step 65 [5,13,8,10,8,z] a.val).take 6 := by
    simpa only [entry] using out65
  have image66 : (rows.getD (base+67) []).take 6=
      (step 66 [11,6,18,0,18,u] b.val).take 6 := by
    simpa only [q66] using out66
  have image67 : (rows.getD (base+68) []).take 6=
      (step 67 [11,8,15,9,9,v] c.val).take 6 := by
    simpa only [q67] using out67
  have sixth66 : u=z%10+(z+a.val)%10 :=
    (take_value _ _ 6 5 (by decide) image65).trans (sixth66_image z a.val)
  have sixth67 : v=(u+1)%10+(18+(u+b.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) image66).trans (sixth67_image u b.val)
  have rec65 := actual_cut width rows hc (base+65) (by omega)
    5 hw6 _ entry a acut
  have rec67 := actual_cut width rows hc (base+67) (by omega)
    5 hw6 _ q67 c ccut
  have first : (z+a.val)/10=1 := rec65.symm.trans prior.cut65_five
  have third : (v+c.val)/10=0 := rec67.symm.trans prior.cut67_five
  have selected := sixth_small_values z a.val u b.val v c.val hz
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) first sixth66 sixth67 third
  exact ⟨u,v,a,b,c,{
    prior := prior, source_bound := hz, q65 := entry, q66 := q66, q67 := q67,
    acut := acut, bcut := bcut, ccut := ccut,
    image65 := image65, image66 := image66, image67 := image67,
    first := first, third := third, sixth66 := sixth66, sixth67 := sixth67,
    selected := selected }⟩

theorem caps_phase65_thirteen_eight_ten_eight_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (hz : z≤13)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,10,8,z]) : False := by
  obtain ⟨u,v,a,b,c,p⟩ := caps_phase65_thirteen_eight_ten_eight_small_profile
    width rows hc base hb z hz entry
  have later : Terminal56SixSixteenSixteenTwoEightLate.Small65Profile rows base := by
    rcases p.selected with h9 | h10
    · have source : (rows.getD (base+65) []).take 6=
          [5,13,8,10,8,9+(0 : Fin 3).val] := by
        simpa only [h9] using entry
      exact Terminal56SixSixteenSixteenTwoEightLate.caps_small65_profile
        width rows hc base hb (0 : Fin 3) source
    · have source : (rows.getD (base+65) []).take 6=
          [5,13,8,10,8,9+(1 : Fin 3).val] := by
        simpa only [h10] using entry
      exact Terminal56SixSixteenSixteenTwoEightLate.caps_small65_profile
        width rows hc base hb (1 : Fin 3) source
  have values := Terminal56SixSixteenSixteenTwoEightLate.small65_values
    _ _ _ _ _ _ _ _ _ later.selected
  have selected : (rows.getD (base+69) []).getD 4 0∈[0,9] := values.2.1
  have q69 : (rows.getD (base+69) []).take 5=
      [12,10,1,0,(rows.getD (base+69) []).getD 4 0] := later.q69
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with zero | nine
  · have entry69 : (rows.getD (base+69) []).take 5=[12,10,1,0,0] := by
      simpa only [zero] using q69
    exact Terminal69OneZeroZeroClosed.caps_phase69_one_zero_zero_excluded
      width rows hc base hb entry69
  · have entry69 : (rows.getD (base+69) []).take 5=[12,10,1,0,9] := by
      simpa only [nine] using q69
    exact Terminal69OneZeroNineClosed.caps_phase69_one_zero_nine_excluded
      width rows hc base hb entry69

#print axioms caps_phase65_thirteen_eight_ten_eight_small_profile
#print axioms caps_phase65_thirteen_eight_ten_eight_small_excluded
end W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosed
