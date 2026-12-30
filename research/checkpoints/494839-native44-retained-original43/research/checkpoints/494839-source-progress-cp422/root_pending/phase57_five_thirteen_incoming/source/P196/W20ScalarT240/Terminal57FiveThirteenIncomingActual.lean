import Lean
import P196.W20ScalarT240.Terminal57FiveThirteenIncomingAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual

namespace W20ScalarT240.Terminal57FiveThirteenIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196Thirteen57Edge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196Thirteen57Edge

elab "p196Thirteen57Extend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196Thirteen57Extend

elab "p196Thirteen57Value" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196Thirteen57Value

elab "p196Thirteen57Forward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196Thirteen57Forward

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u : Fin 19) (a b : Fin 2) : Prop where
  prior : ∃ v : Fin 19, ∃ B : Fin 2,
    Terminal55SevenFifth.Source56Profile rows base v B
  width_six : 6≤width
  uval : u.val=(rows.getD (base+56) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  bcut : b.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,3,u.val]
  q57 : (rows.getD (base+57) []).take 5=image57 u.val a.val
  source_cut : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0
  fifth_bounds : 3≤(rows.getD (base+57) []).getD 4 0 ∧
    (rows.getD (base+57) []).getD 4 0≤9

theorem caps_phase57_five_thirteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    ∃ u : Fin 19, ∃ a b : Fin 2, ActualProfile width rows base u a b := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six width rows hc base hb hfive
  obtain ⟨v,B,old⟩ := Terminal55SevenFifth.caps_phase57_five_source56_profile
    width rows hc base hb hfive
  have fourth := take_value _ _ 4 3 (by decide) old.fixed57
  change (rows.getD (base+57) []).getD 3 0=10+v.val at fourth
  have v3 : v.val=3 := by omega
  have fixed56 : (rows.getD (base+56) []).take 5=[14,12,15,9,3] := by
    simpa only [v3] using old.q56
  have cut57 := (Terminal57FiveHighFifth.caps_phase57_five_remaining_values
    width rows hc base hb hfive).2 hthirteen
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (by omega))
  let u0 := (rows.getD (base+56) []).getD 5 0
  have raw56 : (rows.getD (base+56) []).take 6=[14,12,15,9,3,u0] := by
    calc
      _ = (rows.getD (base+56) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by rw [ports56.1]; omega)
      _ = [14,12,15,9,3,u0] := by rw [fixed56]; rfl
  have ub : u0≤18 := ports56.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw56]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,3,u.val] := raw56
  obtain ⟨a,acut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  have q57 : (rows.getD (base+57) []).take 5=image57 u.val a.val := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) a.val).take 5 at out56
    simpa only [q56,image57] using out56
  have lower : 3≤(rows.getD (base+57) []).getD 4 0 := by
    rw [take_value _ _ 5 4 (by decide) q57]
    exact image_fifth_lower u.val a.val (Nat.le_of_lt_succ u.isLt)
      (Nat.le_of_lt_succ a.isLt)
  have hw5 : 5≤width := by omega
  obtain ⟨b,bcut,_⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (by omega))
  have index4 : 4<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  have recurrence := highCarryAt_eq (rows.getD (base+57) [])
    (scalarCarry (base+57)) 4 index4
  rw [cut57,←bcut] at recurrence
  have upper : (rows.getD (base+57) []).getD 4 0≤9 := by omega
  exact ⟨u,a,b,{
    prior := ⟨v,B,old⟩
    width_six := hw6
    uval := rfl
    acut := acut
    bcut := bcut
    q56 := q56
    q57 := q57
    source_cut := cut57
    fifth_bounds := ⟨lower,upper⟩ }⟩

theorem caps_phase57_five_thirteen_fifth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hthirteen : (rows.getD (base+57) []).getD 3 0=13) :
    3≤(rows.getD (base+57) []).getD 4 0 ∧
      (rows.getD (base+57) []).getD 4 0≤9 := by
  obtain ⟨u,a,b,p⟩ := caps_phase57_five_thirteen_incoming_profile
    width rows hc base hb hfive hthirteen
  exact p.fifth_bounds

#print axioms caps_phase57_five_thirteen_incoming_profile
#print axioms caps_phase57_five_thirteen_fifth_bounds
end W20ScalarT240.Terminal57FiveThirteenIncoming
