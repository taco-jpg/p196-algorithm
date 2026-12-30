import Lean
import P196.W20ScalarT240.Terminal61SixFourSevenClosedActual
import P196.W20ScalarT240.Terminal57SevenFourthRefined
import P196.W20ScalarT240.Terminal57SevenFourteenHighCutsActual

namespace W20ScalarT240.Terminal57SevenSevenCarryRefined
open ColumnNormalization Terminal57SevenFourthFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SevenSevenCarryValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.take_value)
private abbrev take_value := p196SevenSevenCarryValue
elab "p196SevenSevenCarryTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.take_succ_getD)
private abbrev take_succ_getD := p196SevenSevenCarryTakeSucc
elab "p196SevenSevenCarryEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.actual_edge)
private abbrev actual_edge := p196SevenSevenCarryEdge
elab "p196SevenSevenCarryPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.phase_lt)
private abbrev phase_lt := p196SevenSevenCarryPhase

private theorem ten_rows (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Profile z a b c q58 q59 q60 q61) (hz : z=10) :
    q61=[7,6,4,7+c] := by
  rcases p with p | p
  · rcases p.1 with bad | bad <;> omega
  · exact p.2.2.2.2.2

private theorem fourteen_rows (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Profile z a b c q58 q59 q60 q61) (hz : z=14) :
    q58=[16,18,14,15,9] ∧ q59=[15,16,14,11,5+b] ∧
    q60=[11,14,10,3,11+2*b+c] ∧ q61=[7,6,4,5+2*b+c] := by
  rcases p with p | p
  · exact p.2.2
  · have bad := p.1
    omega

structure RefinedProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57SevenFourthFifth.ActualProfile rows base z a b c d
  late_pairs : ((Q rows base 61).getD 3 0,H rows base 64 3)∈[(6,0),(8,1)]
  ten_future : z.val=10 →
    c.val=1 ∧ (Q rows base 61).take 4=[7,6,4,8] ∧ H rows base 64 3=1
  fourteen_future : z.val=14 →
    b.val=0 ∧ c.val=1 ∧
    (Q rows base 58).take 5=[16,18,14,15,9] ∧
    (Q rows base 59).take 5=[15,16,14,11,5] ∧
    (Q rows base 60).take 5=[11,14,10,3,12] ∧
    (Q rows base 61).take 4=[7,6,4,6] ∧ H rows base 64 3=0

theorem refine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Fin 19) (a b c d : Fin 2)
    (p : Terminal57SevenFourthFifth.ActualProfile rows base z a b c d) :
    RefinedProfile rows base z a b c d := by
  have entry : (Q rows base 57).take 4=[8,9,7,7] := by
    simpa only [List.take_take] using congrArg (List.take 4) p.q57
  have oldPairs := Terminal57SevenFourthRefined.caps_phase57_seven_fourth_late_pairs
    width rows hc base hb entry
  have notSeven : (Q rows base 61).getD 3 0≠7 := by
    intro h7
    have width5 := caps_width_five width rows hc
    have ports61 := edge_ports width (base+61) _ _
      (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
    have index3 : 3<(Q rows base 61).length := by rw [ports61.1]; omega
    have q61 : (Q rows base 61).take 4=[7,6,4,7] := by
      rw [take_succ_getD _ 3 index3,p.entry61,h7]
    exact Terminal61SixFourSevenClosed.caps_phase61_six_four_seven_excluded
      width rows hc base hb q61
  have pairs : ((Q rows base 61).getD 3 0,H rows base 64 3)∈[(6,0),(8,1)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at oldPairs ⊢
    omega
  have ten : z.val=10 →
      c.val=1 ∧ (Q rows base 61).take 4=[7,6,4,8] ∧ H rows base 64 3=1 := by
    intro hz
    have model := ten_rows _ _ _ _ _ _ _ _ p.scalar hz
    have q61 : (Q rows base 61).take 4=[7,6,4,7+c.val] := p.q61.trans model
    have value : (Q rows base 61).getD 3 0=7+c.val :=
      take_value _ _ 4 3 (by decide) q61
    have c1 : c.val=1 := by
      have cb := Nat.le_of_lt_succ c.isLt
      omega
    have fixed : (Q rows base 61).take 4=[7,6,4,8] := by
      simpa only [c1] using q61
    have cut : H rows base 64 3=1 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
      omega
    exact ⟨c1,fixed,cut⟩
  have fourteen : z.val=14 →
      b.val=0 ∧ c.val=1 ∧
      (Q rows base 58).take 5=[16,18,14,15,9] ∧
      (Q rows base 59).take 5=[15,16,14,11,5] ∧
      (Q rows base 60).take 5=[11,14,10,3,12] ∧
      (Q rows base 61).take 4=[7,6,4,6] ∧ H rows base 64 3=0 := by
    intro hz
    have model := fourteen_rows _ _ _ _ _ _ _ _ p.scalar hz
    have q61 : (Q rows base 61).take 4=[7,6,4,5+2*b.val+c.val] :=
      p.q61.trans model.2.2.2
    have value : (Q rows base 61).getD 3 0=5+2*b.val+c.val :=
      take_value _ _ 4 3 (by decide) q61
    have noBoth : ¬(b.val=1 ∧ c.val=1) := by
      rintro ⟨b1,c1⟩
      have source : (Q rows base 57).take 5=[8,9,7,7,14] := by
        simpa only [hz] using p.q57
      exact Terminal57SevenFourteenHighCuts.caps_phase57_seven_fourteen_high_cuts_excluded
        width rows hc base hb source (p.bcut.symm.trans b1) (p.ccut.symm.trans c1)
    have selected : b.val=0 ∧ c.val=1 := by
      have bb := Nat.le_of_lt_succ b.isLt
      have cb := Nat.le_of_lt_succ c.isLt
      have cover := pairs
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cover
      omega
    have q58 := p.q58.trans model.1
    have q59 : (Q rows base 59).take 5=[15,16,14,11,5] := by
      simpa only [selected.1,Nat.add_zero] using p.q59.trans model.2.1
    have q60 : (Q rows base 60).take 5=[11,14,10,3,12] := by
      simpa only [selected.1,selected.2] using p.q60.trans model.2.2.1
    have fixed61 : (Q rows base 61).take 4=[7,6,4,6] := by
      simpa only [selected.1,selected.2] using q61
    have cut : H rows base 64 3=0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
      omega
    exact ⟨selected.1,selected.2,q58,q59,q60,fixed61,cut⟩
  exact { prior := p, late_pairs := pairs, ten_future := ten, fourteen_future := fourteen }

theorem caps_phase57_seven_seven_carry_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 4=[8,9,7,7]) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, RefinedProfile rows base z a b c d := by
  obtain ⟨z,a,b,c,d,p⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb entry
  exact ⟨z,a,b,c,d,refine_profile width rows hc base hb z a b c d p⟩

theorem caps_phase57_seven_ten_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,10]) :
    H rows base 59 5=1 ∧ (Q rows base 61).take 4=[7,6,4,8] ∧ H rows base 64 3=1 := by
  have entry4 : (Q rows base 57).take 4=[8,9,7,7] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨z,a,b,c,d,p⟩ :=
    caps_phase57_seven_seven_carry_profile width rows hc base hb entry4
  have hz : z.val=10 := p.prior.zval.trans (take_value _ _ 5 4 (by decide) entry)
  have future := p.ten_future hz
  exact ⟨p.prior.ccut.symm.trans future.1,future.2⟩

theorem caps_phase57_seven_fourteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,14]) :
    H rows base 58 5=0 ∧ H rows base 59 5=1 ∧
    (Q rows base 58).take 5=[16,18,14,15,9] ∧
    (Q rows base 59).take 5=[15,16,14,11,5] ∧
    (Q rows base 60).take 5=[11,14,10,3,12] ∧
    (Q rows base 61).take 4=[7,6,4,6] ∧ H rows base 64 3=0 := by
  have entry4 : (Q rows base 57).take 4=[8,9,7,7] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨z,a,b,c,d,p⟩ :=
    caps_phase57_seven_seven_carry_profile width rows hc base hb entry4
  have hz : z.val=14 := p.prior.zval.trans (take_value _ _ 5 4 (by decide) entry)
  have future := p.fourteen_future hz
  exact ⟨p.prior.bcut.symm.trans future.1,p.prior.ccut.symm.trans future.2.1,
    future.2.2⟩

#print axioms refine_profile
#print axioms caps_phase57_seven_seven_carry_profile
#print axioms caps_phase57_seven_ten_future
#print axioms caps_phase57_seven_fourteen_future
end W20ScalarT240.Terminal57SevenSevenCarryRefined
