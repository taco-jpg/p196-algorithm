import Lean
import P196.W20ScalarT240.Terminal57FiveThirteenFutureAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal57FiveHighMiddleActual
import P196.W20ScalarT240.Terminal57FiveFifteenTenClosedActual

namespace W20ScalarT240.Terminal57FiveThirteenFuture
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196Thirteen57FutureEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196Thirteen57FutureEdge

elab "p196Thirteen57FutureExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196Thirteen57FutureExtend

elab "p196Thirteen57FutureValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196Thirteen57FutureValue

elab "p196Thirteen57FutureForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196Thirteen57FutureForward


theorem caps_phase60_seven_to_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry60 : (rows.getD (base+60) []).take 5=[11,14,3,18,7])
    (entry61 : (rows.getD (base+61) []).take 4=[7,8,12,16]) : False := by
  have hw5 : 5≤width := by omega
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (by omega))
  let u0 := (rows.getD (base+60) []).getD 5 0
  have raw60 : (rows.getD (base+60) []).take 6=[11,14,3,18,7,u0] := by
    calc
      _ = (rows.getD (base+60) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by rw [ports60.1]; omega)
      _ = [11,14,3,18,7,u0] := by rw [entry60]; rfl
  have ub : u0≤18 := ports60.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw60]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q60 : (rows.getD (base+60) []).take 6=[11,14,3,18,7,u.val] := raw60
  obtain ⟨a,acut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=
      (step 60 [11,14,3,18,7,u.val] a.val).take 5 := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) a.val).take 5 at out60
    simpa only [q60] using out60
  have lower : 7≤(rows.getD (base+61) []).getD 4 0 := by
    rw [take_value _ _ 5 4 (by decide) q61]
    exact source60_fifth_lower u a
  have entry3 : (rows.getD (base+61) []).take 3=[7,8,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry61
  obtain ⟨w,A,B,C,D,prior⟩ := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 12 (Or.inr rfl) entry3
  have w16 : w.val=16 := prior.wval.trans (take_value _ _ 4 3 (by decide) entry61)
  have gates := Terminal57FiveFifteenTenClosed.sixteen_ports
    w.val A.val C.val D.val _ prior.selection w16
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 :=
    prior.acut.symm.trans gates.1
  obtain ⟨b,bcut,_⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (by omega))
  have i4 : 4<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have recurrence := highCarryAt_eq (rows.getD (base+61) [])
    (scalarCarry (base+61)) 4 i4
  rw [cut61,←bcut] at recurrence
  have upper : (rows.getD (base+61) []).getD 4 0≤10 := by omega
  have literal61 : (rows.getD (base+61) []).take 5=
      [7,8,12,16,(rows.getD (base+61) []).getD 4 0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++
        [(rows.getD (base+61) []).getD 4 0] := take_succ_getD _ 4 i4
      _ = _ := by rw [entry61]
  exact Terminal57FiveFifteenTenClosed.caps_phase61_eight_twelve_sixteen_small_fifth_excluded
    width rows hc base hb _ lower upper literal61

theorem caps_phase57_five_thirteen_return_not_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    (rows.getD (base+61) []).getD 3 0≠16 := by
  intro sixteen
  have cut57 := (Terminal57FiveHighFifth.caps_phase57_five_remaining_values
    width rows hc base hb hfive).2 hthirteen
  obtain ⟨w,x,v,a,b,c,d,p⟩ := Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
    width rows hc base hb hfive (Or.inl ⟨hthirteen,cut57⟩)
  have selected := p.selection
  rw [sixteen] at selected
  have forced := selected_sixteen v.val c.val _ selected
  have v13 : v=(13 : Fin 19) := Fin.ext forced.1
  have c1 : c=(1 : Fin 2) := Fin.ext forced.2.1
  have rowsFixed := thirteen_one_rows d
  have entry60 : (rows.getD (base+60) []).take 5=[11,14,3,18,7] := by
    have q := p.q60
    rw [v13,c1] at q
    exact q.trans rowsFixed.1
  have entry61 : (rows.getD (base+61) []).take 4=[7,8,12,16] := by
    have q := p.q61
    rw [v13,c1] at q
    exact q.trans rowsFixed.2
  exact caps_phase60_seven_to_sixteen_excluded width rows hc base hb
    (Terminal55SevenFifth.caps_phase57_five_width_six width rows hc base hb hfive)
    entry60 entry61

theorem caps_phase57_five_thirteen_middle_not_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    (rows.getD (base+59) []).getD 4 0≠13 := by
  intro middle13
  have cut57 := (Terminal57FiveHighFifth.caps_phase57_five_remaining_values
    width rows hc base hb hfive).2 hthirteen
  obtain ⟨w,x,v,a,b,c,d,p⟩ := Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
    width rows hc base hb hfive (Or.inl ⟨hthirteen,cut57⟩)
  have v13val : v.val=13 := p.vval.trans middle13
  have v13 : v=(13 : Fin 19) := Fin.ext v13val
  have selected := p.selection
  rw [v13val] at selected
  have forced := selected_thirteen c.val _ _ selected
  rcases forced.2 with ⟨zero,fifteen⟩ | ⟨one,sixteen⟩
  · have c0 : c=(0 : Fin 2) := Fin.ext zero
    have entry61 : (rows.getD (base+61) []).take 4=[7,8,12,15] := by
      have q := p.q61
      rw [v13,c0] at q
      exact q.trans (thirteen_zero_row d)
    exact Terminal61EightTwelveFifteenClosed.caps_phase61_eight_twelve_fifteen_excluded
      width rows hc base hb entry61
  · exact caps_phase57_five_thirteen_return_not_sixteen width rows hc base hb
      hfive hthirteen sixteen

#print axioms caps_phase60_seven_to_sixteen_excluded
#print axioms caps_phase57_five_thirteen_return_not_sixteen
#print axioms caps_phase57_five_thirteen_middle_not_thirteen
end W20ScalarT240.Terminal57FiveThirteenFuture
