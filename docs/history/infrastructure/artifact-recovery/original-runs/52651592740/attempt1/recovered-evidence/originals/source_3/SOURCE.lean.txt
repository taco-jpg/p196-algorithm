import Lean
import P196.W20ScalarT240.Terminal57FiveFifteenLowClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal57FiveHighActual

namespace W20ScalarT240.Terminal57FiveFifteenLowClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFifteenLowEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFifteenLowEdge

elab "p196FiveFifteenLowPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFifteenLowPhaseLt

elab "p196FiveFifteenLowForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFifteenLowForward

elab "p196FiveFifteenLowValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFifteenLowValue

elab "p196FiveFifteenLowTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFifteenLowTakeSucc

/-- The complete accepted return profile is retained at the original caller.
Only fresh actual58/59/60 cut5 inlets are added. -/
theorem caps_phase57_five_fifteen_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hlow : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=0) : False := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have prior := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
    width rows hc base hb hfive
  obtain ⟨w,a,b,c,d,old⟩ := prior.prior.forward
  have wFifteen : w.val=15 := old.wval.trans hfifteen
  have aZero : a.val=0 := old.acut.trans hlow
  have aEq : a=(0 : Fin 2) := Fin.ext aZero
  have selected := selected_fifteen_low w.val a.val c.val _ _
    old.selection wFifteen aZero
  have cut59 : highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 4=1 := old.ccut.symm.trans selected.1
  have third61 : (rows.getD (base+61) []).getD 2 0=11 :=
    (take_value _ _ 3 2 (by decide) old.q61).trans selected.2.2
  have good : (rows.getD (base+61) []).getD 3 0∈[10,11,14,15] := by
    rcases prior.returns with eleven | twelve
    · exact eleven.2.1
    · exact False.elim ((by decide : (11 : Nat)≠12) (third61.symm.trans twelve.1))
  have model58 : Terminal57FiveHigh.row58 w.val a=
      Terminal57FiveHigh.row58 15 (0 : Fin 2) := by rw [wFifteen,aEq]
  have q58four : (rows.getD (base+58) []).take 4=[16,18,11,10] :=
    old.q58.trans (model58.trans old_row58)
  have model59 : Terminal57FiveHigh.row59 w.val a b=
      Terminal57FiveHigh.row59 15 (0 : Fin 2) b := by rw [wFifteen,aEq]
  have q59four : (rows.getD (base+59) []).take 4=[15,16,11,3] :=
    old.q59.trans (model59.trans (old_row59 b))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  let u0 := (rows.getD (base+58) []).getD 4 0
  have q58raw : (rows.getD (base+58) []).take 5=[16,18,11,10,u0] := by
    calc
      _ = (rows.getD (base+58) []).take 4 ++ [u0] :=
        take_succ_getD _ 4 (by rw [ports58.1]; omega)
      _ = [16,18,11,10,u0] :=
        congrArg (fun q : List Nat => q ++ [u0]) q58four
  have ub : u0≤18 := ports58.2.2.1 u0
    (List.mem_of_mem_take (by rw [q58raw]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q58 : (rows.getD (base+58) []).take 5=[16,18,11,10,u.val] := q58raw
  obtain ⟨B,Bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have shifted : (rows.getD (base+59) []).take 5=shifted59 u.val B.val := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) B.val).take 5 at out58
    simpa only [q58,shifted59] using out58
  have upper59 : (rows.getD (base+59) []).getD 4 0≤10 := by
    rw [take_value _ _ 5 4 (by decide) shifted]
    exact shifted59_upper u B
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have i4 : 4<(rows.getD (base+59) []).length := by rw [ports59.1]; omega
  let v : Fin 11 := ⟨(rows.getD (base+59) []).getD 4 0,
    Nat.lt_succ_of_le upper59⟩
  have q59 : (rows.getD (base+59) []).take 5=[15,16,11,3,v.val] := by
    calc
      _ = (rows.getD (base+59) []).take 4 ++ [v.val] := take_succ_getD _ 4 i4
      _ = [15,16,11,3,v.val] :=
        congrArg (fun q : List Nat => q ++ [v.val]) q59four
  obtain ⟨C,Ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨D,Dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have link59 : highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 4=(v.val+C.val)/10 := by
    calc
      _ = ((rows.getD (base+59) []).getD 4 0+
          highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5)/10 :=
        highCarryAt_eq _ _ 4 i4
      _ = (v.val+C.val)/10 := by rw [←Ccut]
  have source : (v.val+C.val)/10=1 := link59.symm.trans cut59
  have q60 : (rows.getD (base+60) []).take 5=late60 v C := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) C.val).take 5 at out59
    simpa only [q59,late60] using out59
  have q61 : (rows.getD (base+61) []).take 4=late61 v C D := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) D.val).take 4 at out60
    simpa only [q60,late61] using out60
  have bad : (rows.getD (base+61) []).getD 3 0∈[8,9,17,18] := by
    rw [take_value _ _ 4 3 (by decide) q61]
    exact late_fourth_cases v C D source
  exact disjoint_fourth _ bad good

theorem caps_phase57_five_fifteen_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1 := by
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have bit := ports.2.2.2.2.1 4
  by_cases zero : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=0
  · exact False.elim (caps_phase57_five_fifteen_low_excluded
      width rows hc base hb hfive hfifteen zero)
  · omega

theorem caps_phase57_five_fifteen_prefix_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 4=[8,9,5,15]) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1 :=
  caps_phase57_five_fifteen_cut_one width rows hc base hb
    (take_value _ _ 4 2 (by decide) entry)
    (take_value _ _ 4 3 (by decide) entry)

#print axioms caps_phase57_five_fifteen_low_excluded
#print axioms caps_phase57_five_fifteen_cut_one
#print axioms caps_phase57_five_fifteen_prefix_cut_one
end W20ScalarT240.Terminal57FiveFifteenLowClosed
