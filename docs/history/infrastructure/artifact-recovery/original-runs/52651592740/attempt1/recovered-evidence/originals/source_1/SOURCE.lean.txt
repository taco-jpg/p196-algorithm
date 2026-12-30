import Lean
import P196.W20ScalarT240.Terminal57FiveTenClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal57FiveHighActual

namespace W20ScalarT240.Terminal57FiveTenClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveTenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveTenEdge

elab "p196FiveTenPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveTenPhaseLt

elab "p196FiveTenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveTenForward

elab "p196FiveTenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveTenValue

elab "p196FiveTenTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveTenTakeSucc

/-- The full accepted source56 profile supplies its fifth-zero coordinate.
The next actual56 inlet stays separate from the retained cut5 witness. -/
theorem caps_phase57_five_ten_fifth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hten : (rows.getD (base+57) []).getD 3 0=10) :
    (rows.getD (base+57) []).getD 4 0≤10 := by
  have hw := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  obtain ⟨v,b,prior⟩ := Terminal55SevenFifth.caps_phase57_five_source56_profile
    width rows hc base hb hfive
  have fourth : (rows.getD (base+57) []).getD 3 0=10+v.val :=
    take_value _ _ 4 3 (by decide) prior.fixed57
  have vzero : v.val=0 := by rw [hten] at fourth; omega
  have q56five : (rows.getD (base+56) []).take 5=[14,12,15,9,0] := by
    simpa only [vzero] using prior.q56
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  have h5 : 5<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
  let u0 := (rows.getD (base+56) []).getD 5 0
  have q56raw : (rows.getD (base+56) []).take 6=[14,12,15,9,0,u0] := by
    calc
      _ = (rows.getD (base+56) []).take 5 ++ [u0] := take_succ_getD _ 5 h5
      _ = [14,12,15,9,0,u0] :=
        congrArg (fun q : List Nat => q ++ [u0]) q56five
  have ub : u0≤18 := ports56.2.2.1 u0
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,0,u.val] := q56raw
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw 5 (by decide)
  have q57 : (rows.getD (base+57) []).take 5=incoming57 u d := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) d.val).take 5 at out56
    simpa only [q56,incoming57] using out56
  have value := take_value _ _ 5 4 (by decide) q57
  rw [value]
  exact incoming_fifth_upper u d

/-- The accepted forward selection fixes two old cut4 values. Fresh cut5
inlets are transported separately, and the final contradiction is at actual59. -/
theorem caps_phase57_five_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hten : (rows.getD (base+57) []).getD 3 0=10) : False := by
  have hw := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw
  have upper := caps_phase57_five_ten_fifth_upper width rows hc base hb hfive hten
  have prior := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
    width rows hc base hb hfive
  obtain ⟨w,a,b,c,d,old⟩ := prior.prior.forward
  have wten : w.val=10 := old.wval.trans hten
  have selected := old.selection
  rw [wten] at selected
  have cuts := selected_ten_cuts a.val c.val _ _ selected
  have cut57 : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=1 := old.acut.symm.trans cuts.1
  have cut59 : highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 4=1 := old.ccut.symm.trans cuts.2
  have q57four : (rows.getD (base+57) []).take 4=[8,9,5,10] := by
    simpa only [wten] using old.q57
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have h4 : 4<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  let x : Fin 19 := ⟨(rows.getD (base+57) []).getD 4 0,
    Nat.lt_of_le_of_lt upper (by decide : 10<19)⟩
  have q57 : (rows.getD (base+57) []).take 5=[8,9,5,10,x.val] := by
    calc
      _ = (rows.getD (base+57) []).take 4 ++ [x.val] := take_succ_getD _ 4 h4
      _ = [8,9,5,10,x.val] :=
        congrArg (fun q : List Nat => q ++ [x.val]) q57four
  obtain ⟨A,Acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨B,Bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have link57 : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=(x.val+A.val)/10 := by
    calc
      _ = ((rows.getD (base+57) []).getD 4 0+
          highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)/10 :=
        highCarryAt_eq _ _ 4 h4
      _ = (x.val+A.val)/10 := by rw [←Acut]
  have source : (x.val+A.val)/10=1 := link57.symm.trans cut57
  have q58 : (rows.getD (base+58) []).take 5=
      Terminal57FiveHighFifth.row58 10 x A := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) A.val).take 5 at out57
    simpa only [q57,Terminal57FiveHighFifth.row58] using out57
  have q59 : (rows.getD (base+59) []).take 5=
      Terminal57FiveHighFifth.row59 10 x A B := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) B.val).take 5 at out58
    simpa only [q58,Terminal57FiveHighFifth.row59] using out58
  have value59 := take_value _ _ 5 4 (by decide) q59
  have fifth59Bound : (rows.getD (base+59) []).getD 4 0≤3 := by
    rw [value59]
    exact fifth59_small x A B upper source
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have i4 : 4<(rows.getD (base+59) []).length := by rw [ports59.1]; omega
  have bit59 := ports59.2.2.2.2.1 5
  have zero : ((rows.getD (base+59) []).getD 4 0+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5)/10=0 := by
    omega
  have link59 := highCarryAt_eq (rows.getD (base+59) [])
    (scalarCarry (base+59)) 4 i4
  exact Nat.zero_ne_one ((link59.trans zero).symm.trans cut59)

theorem caps_phase57_five_ten_prefix_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 4=[8,9,5,10]) : False :=
  caps_phase57_five_ten_excluded width rows hc base hb
    (take_value _ _ 4 2 (by decide) entry)
    (take_value _ _ 4 3 (by decide) entry)

#print axioms caps_phase57_five_ten_fifth_upper
#print axioms caps_phase57_five_ten_excluded
#print axioms caps_phase57_five_ten_prefix_excluded
end W20ScalarT240.Terminal57FiveTenClosed
