import Lean
import P196.W20ScalarT240.Terminal54FifteenSourceClosedAlgebra
import P196.W20ScalarT240.Terminal53TwoFourthActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.Terminal57SixtyFiveRefined

namespace W20ScalarT240.Terminal54FifteenSourceClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FifteenSourceEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.actual_edge)
private abbrev actual_edge := p196FifteenSourceEdge
elab "p196FifteenSourceExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196FifteenSourceExtend
elab "p196FifteenSourceValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196FifteenSourceValue
elab "p196FifteenSourceForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53TwoFourthActual
    `W20ScalarT240.Terminal53TwoFourth.actual_forward)
private abbrev actual_forward := p196FifteenSourceForward

theorem caps_phase54_fifteen_source_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 5)
    (entry54 : (rows.getD (base+54) []).take 4=«prefix» i)
    (entry55 : (rows.getD (base+55) []).take 4=[7,6,7,15])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0)
    (entry56 : (rows.getD (base+56) []).take 4=[14,12,15,10])
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7]) : False := by
  have hw5 := caps_width_five width rows hc
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  let pv := (rows.getD (base+54) []).getD 4 0
  have raw54 : (rows.getD (base+54) []).take 5=«prefix» i ++ [pv] := by
    calc
      _ = (rows.getD (base+54) []).take 4 ++ [pv] :=
        take_succ_getD _ 4 (by rw [ports54.1]; omega)
      _ = «prefix» i ++ [pv] := congrArg (fun q : List Nat => q ++ [pv]) entry54
  have pb : pv≤18 := ports54.2.2.1 pv
    (List.mem_of_mem_take (by rw [raw54]; simp))
  let p : Fin 19 := ⟨pv,Nat.lt_succ_of_le pb⟩
  have q54 : (rows.getD (base+54) []).take 5=«prefix» i ++ [p.val] := raw54
  obtain ⟨a,acut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 5 (by decide) hw5 5 (by decide)
  have q55 : (rows.getD (base+55) []).take 5=row55 i p a := by
    simpa only [q54,row55] using out54
  obtain ⟨b,bcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  have q56 : (rows.getD (base+56) []).take 5=row56 i p a b := by
    simpa only [q55,row56] using out55
  obtain ⟨c,ccut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw5 4 (by decide)
  have q57 : (rows.getD (base+57) []).take 4=row57 i p a b c := by
    simpa only [q56,row57] using out56
  have head55 : (row55 i p a).take 4=[7,6,7,15] := by
    have crop : (rows.getD (base+55) []).take 4=(row55 i p a).take 4 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)]
        using congrArg (List.take 4) q55
    exact crop.symm.trans entry55
  have head56 : (row56 i p a b).take 4=[14,12,15,10] := by
    have crop : (rows.getD (base+56) []).take 4=(row56 i p a b).take 4 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)]
        using congrArg (List.take 4) q56
    exact crop.symm.trans entry56
  have head57 : (row57 i p a b c).take 3=[8,9,7] := by
    have crop : (rows.getD (base+57) []).take 3=(row57 i p a b c).take 3 := by
      simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
        using congrArg (List.take 3) q57
    exact crop.symm.trans entry57
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (by omega))
  have link := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 4
    (by rw [ports55.1]; omega)
  rw [cut55,take_value _ _ 5 4 (by decide) q55,←bcut] at link
  have source_cut : ((row55 i p a).getD 4 0+b.val)/10=0 := link.symm
  have bad := forbidden_fourth i p a b c head55 source_cut head56 head57
  have good := (Terminal57SixtyFive.caps_phase57_nine_fourth_refined
    width rows hc base hb entry57).1
  have value : (rows.getD (base+57) []).getD 3 0=
      (row57 i p a b c).getD 3 0 := take_value _ _ 4 3 (by decide) q57
  rw [value] at good
  exact disjoint_fourth _ bad good

theorem caps_phase54_fifteen_triple_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (j : Fin 3)
    (entry54 : (rows.getD (base+54) []).take 3=triple j)
    (entry55 : (rows.getD (base+55) []).take 4=[7,6,7,15])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0)
    (entry56 : (rows.getD (base+56) []).take 4=[14,12,15,10])
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7]) : False := by
  have hw4 : 4≤width :=
    Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc (base+54) (by omega))
  let xv := (rows.getD (base+54) []).getD 3 0
  have raw54 : (rows.getD (base+54) []).take 4=triple j ++ [xv] := by
    calc
      _ = (rows.getD (base+54) []).take 3 ++ [xv] :=
        take_succ_getD _ 3 (by rw [ports54.1]; omega)
      _ = triple j ++ [xv] := congrArg (fun q : List Nat => q ++ [xv]) entry54
  have xb : xv≤18 := ports54.2.2.1 xv
    (List.mem_of_mem_take (by rw [raw54]; simp))
  let x : Fin 19 := ⟨xv,Nat.lt_succ_of_le xb⟩
  have q54 : (rows.getD (base+54) []).take 4=triple j ++ [x.val] := raw54
  obtain ⟨a,acut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have image : (step 54 (triple j ++ [x.val]) a.val).take 4=[7,6,7,15] := by
    rw [q54] at out54
    exact out54.symm.trans entry55
  obtain ⟨i,selected⟩ := source_inverse j x a image
  exact caps_phase54_fifteen_source_excluded width rows hc base hb i
    (q54.trans selected) entry55 cut55 entry56 entry57

#print axioms caps_phase54_fifteen_source_excluded
#print axioms caps_phase54_fifteen_triple_excluded
end W20ScalarT240.Terminal54FifteenSourceClosed
