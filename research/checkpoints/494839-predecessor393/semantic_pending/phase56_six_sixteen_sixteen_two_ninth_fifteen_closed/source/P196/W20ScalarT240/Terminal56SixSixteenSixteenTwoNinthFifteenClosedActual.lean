import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoNinthFifteenClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoNinthFifteenClosed
open ColumnNormalization Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoNinthFifteenHelper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.actual_edge)
private abbrev actual_edge := p196TwoNinthFifteenHelper0

elab "p196TwoNinthFifteenHelper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.phase_lt)
private abbrev phase_lt := p196TwoNinthFifteenHelper1

elab "p196TwoNinthFifteenHelper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.phase_facts)
private abbrev phase_facts := p196TwoNinthFifteenHelper2

elab "p196TwoNinthFifteenHelper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.take_value)
private abbrev take_value := p196TwoNinthFifteenHelper3

elab "p196TwoNinthFifteenHelper4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.take_succ_getD)
private abbrev take_succ_getD := p196TwoNinthFifteenHelper4

elab "p196TwoNinthFifteenHelper5" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.getD_bound)
private abbrev getD_bound := p196TwoNinthFifteenHelper5

elab "p196TwoNinthFifteenHelper6" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_bound)
private abbrev high_bound := p196TwoNinthFifteenHelper6

elab "p196TwoNinthFifteenHelper7" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.extend_observed)
private abbrev extend_observed := p196TwoNinthFifteenHelper7

elab "p196TwoNinthFifteenHelper8" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.step_observed)
private abbrev step_observed := p196TwoNinthFifteenHelper8

elab "p196TwoNinthFifteenHelper9" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_recurrence)
private abbrev high_recurrence := p196TwoNinthFifteenHelper9

theorem caps_phase65_thirteen_eight_ten_eight_ten_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 7=[5,13,8,10,8,10,9]) : False := by
  have facts65 := phase_facts base 65 hb (by decide)
  have facts66 := phase_facts base 66 hb (by decide)
  have edge65 : edgeB width (base+65) (Q rows base 65) (Q rows base 66)=true := by
    simpa only [facts65.2.1] using actual_edge width rows hc (base+65) facts65.1
  have edge66 : edgeB width (base+66) (Q rows base 66) (Q rows base 67)=true := by
    simpa only [facts66.2.1] using actual_edge width rows hc (base+66) facts66.1
  have ports65 := edge_ports width (base+65) _ _ edge65
  have ports66 := edge_ports width (base+66) _ _ edge66
  have hw : 7≤width := by
    have length := congrArg List.length entry
    have bound : min 7 width=7 := by
      simpa only [List.length_take,ports65.1,List.length_cons,List.length_nil] using length
    omega
  have six : (Q rows base 65).take 6=[5,13,8,10,8,10] := by
    simpa only [List.take_take] using congrArg (List.take 6) entry
  have prior := Terminal56SixSixteenSixteenTwoEightLate.caps_small65_profile
    width rows hc base hb 1 six
  have value65six : X rows base 65 5=10 := take_value _ _ 6 5 (by decide) six
  have value65seven : X rows base 65 6=9 := take_value _ _ 7 6 (by decide) entry
  have selected := prior.selected
  rw [value65six] at selected
  have selected10 := small_ten_ports _ _ _ _ _ _ _ _ selected
  have cut65six : H rows base 65 6=0 := selected10.1
  have cut67six : H rows base 67 6=0 := selected10.2.1
  have rec65 := high_recurrence width rows hc base hb 65 6 (by decide) (by omega)
  rw [cut65six,value65seven] at rec65
  have cut65seven : H rows base 65 7=0 := by
    have bound := high_bound width rows hc base hb 65 7 (by decide)
    omega
  have image65 := step_observed width rows hc base hb 65 (by decide)
    7 (by decide) hw 7 (by decide)
  rw [entry,cut65seven] at image65
  have q66 : (Q rows base 66).take 7=[11,6,18,0,18,0,9] :=
    image65.trans sixty_five_literal
  let b : Fin 2 := ⟨H rows base 66 7,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 66 7 (by decide))⟩
  have image66 := step_observed width rows hc base hb 66 (by decide)
    7 (by decide) hw 7 (by decide)
  rw [q66] at image66
  change (Q rows base 67).take 7=
    (step 66 [11,6,18,0,18,0,9] b.val).take 7 at image66
  have q67 : (Q rows base 67).take 7=[11,8,15,9,9,9,9+b.val] :=
    image66.trans (sixty_six_literal b)
  have value67seven : X rows base 67 6=9+b.val :=
    take_value _ _ 7 6 (by decide) q67
  have rec67 := high_recurrence width rows hc base hb 67 6 (by decide) (by omega)
  rw [cut67six,value67seven] at rec67
  have last := last_zero_ports b.val (H rows base 67 7)
    (Nat.le_of_lt_succ b.isLt) (high_bound width rows hc base hb 67 7 (by decide))
    rec67.symm
  have cut66seven : H rows base 66 7=0 := last.1
  have cut67seven : H rows base 67 7=0 := last.2
  have index65five : 5<(Q rows base 65).length := by rw [ports65.1]; omega
  have index65six : 6<(Q rows base 65).length := by rw [ports65.1]; omega
  have index66five : 5<(Q rows base 66).length := by rw [ports66.1]; omega
  have index66six : 6<(Q rows base 66).length := by rw [ports66.1]; omega
  have value66six : X rows base 66 5=0 := take_value _ _ 7 5 (by decide) q66
  have value66seven : X rows base 66 6=9 := take_value _ _ 7 6 (by decide) q66
  have lo65six := lowCarryAt_succ (Q rows base 65)
    (leftLow (base+65) (cut (base+65))) 5 index65five
  have lo65seven := lowCarryAt_succ (Q rows base 65)
    (leftLow (base+65) (cut (base+65))) 6 index65six
  have lo66six := lowCarryAt_succ (Q rows base 66)
    (leftLow (base+66) (cut (base+66))) 5 index66five
  have lo66seven := lowCarryAt_succ (Q rows base 66)
    (leftLow (base+66) (cut (base+66))) 6 index66six
  change L rows base 65 6=(X rows base 65 5+L rows base 65 5)/10 at lo65six
  change L rows base 65 7=(X rows base 65 6+L rows base 65 6)/10 at lo65seven
  change L rows base 66 6=(X rows base 66 5+L rows base 66 5)/10 at lo66six
  change L rows base 66 7=(X rows base 66 6+L rows base 66 6)/10 at lo66seven
  rw [value65six] at lo65six
  rw [value65seven] at lo65seven
  rw [value66six] at lo66six
  rw [value66seven] at lo66seven
  have bound65 : L rows base 65 5≤1 := ports65.2.2.2.1 5
  have bound66 : L rows base 66 5≤1 := ports66.2.2.2.1 5
  have low65 : L rows base 65 7=1 := by omega
  have low66 : L rows base 66 7=0 := by omega
  have previous : highDigitAt (Q rows base 66) (scalarCarry (base+66)) 6=9 := by
    rw [highDigitAt_eq _ _ 6 index66six,value66seven,cut66seven]
  have time65 : base+66-1=base+65 := by omega
  have clock65 : clock (base+66-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance65 : advance (base+66-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock66 : clock (base+66)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance66 : advance (base+66)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+66)
    (Q rows base 65) (Q rows base 66) (Q rows base 67)
    (by simpa only [time65] using edge65) edge66
    clock65 advance65 clock66 advance66 7 (by decide) hw
    (by simpa only [time65] using low65) (by simpa only [time65] using cut65seven)
    low66 cut66seven (by simpa only [facts66.2.1] using cut67seven) previous

theorem profile_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal56SixSixteenSixteenTwoEightLate.OriginalProfile width rows base)
    (fifteen : X rows base 57 8=15) : False := by
  have port := prior.late.fifteen_port fifteen
  have cut61seven : H rows base 61 7=1 := port.2.2
  have cut65six : H rows base 65 6=0 := by
    rcases prior.future_port with first | second
    · have impossible : (0 : Nat)=1 := first.1.symm.trans cut61seven
      exact False.elim (Nat.zero_ne_one impossible)
    · exact second.2.2.1
  have hw : 8≤width := le_trans (by decide : 8≤11) prior.prior.width_eleven
  let m : Fin 2 := ⟨H rows base 60 9,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 60 9 (by decide))⟩
  let b : Fin 2 := ⟨H rows base 62 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 62 8 (by decide))⟩
  let c : Fin 2 := ⟨H rows base 63 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 63 8 (by decide))⟩
  let d : Fin 2 := ⟨H rows base 64 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 64 8 (by decide))⟩
  let e : Fin 2 := ⟨H rows base 65 7,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 65 7 (by decide))⟩
  have cut61eight : H rows base 61 8=1-m.val :=
    sum_one_complement _ _ port.1
  have q61 : (Q rows base 61).take 8=row61 m := by
    simpa only [row61,port.2.1] using prior.late.q61
  have s61 := step_observed width rows hc base hb 61 (by decide)
    8 (by decide) hw 8 (by decide)
  rw [q61,cut61eight] at s61
  have q62 : (Q rows base 62).take 8=row62 m := s61
  have s62 := step_observed width rows hc base hb 62 (by decide)
    8 (by decide) hw 8 (by decide)
  rw [q62] at s62
  have q63 : (Q rows base 63).take 8=row63 m b := s62
  have s63 := step_observed width rows hc base hb 63 (by decide)
    8 (by decide) hw 8 (by decide)
  rw [q63] at s63
  have q64 : (Q rows base 64).take 8=row64 m b c := s63
  have s64 := step_observed width rows hc base hb 64 (by decide)
    8 (by decide) hw 7 (by decide)
  rw [q64] at s64
  have q65 : (Q rows base 65).take 7=row65 m b c d := s64
  have value65 : X rows base 65 6=(row65 m b c d).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q65
  have rec65 := high_recurrence width rows hc base hb 65 6 (by decide) (by omega)
  rw [cut65six,value65] at rec65
  have gate : ((row65 m b c d).getD 6 0+e.val)/10=0 := rec65.symm
  have chosen := future61_certificate m b c d e gate
  have entry65 : (Q rows base 65).take 7=[5,13,8,10,8,10,9] :=
    q65.trans chosen.2.2.2.2
  exact caps_phase65_thirteen_eight_ten_eight_ten_nine_excluded
    width rows hc base hb entry65

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightLate.OriginalProfile width rows base
  selected :
    X rows base 53 9=4 ∧ H rows base 53 10=1 ∧ H rows base 54 10=0 ∧
      H rows base 55 10=1 ∧ X rows base 54 9=9 ∧ X rows base 55 9=7 ∧
      X rows base 56 9=15 ∧ X rows base 57 8=14 ∧ H rows base 57 9=1 ∧
      X rows base 58 8=9 ∧ X rows base 59 8=7+H rows base 58 9

theorem caps_phase56_six_sixteen_sixteen_two_eight_ninth_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixSixteenSixteenTwoEightLate.caps_phase56_six_sixteen_sixteen_two_eight_late_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  have excluded : X rows base 57 8≠15 := by
    intro fifteen
    exact profile_fifteen_excluded width rows hc base hb prior fifteen
  have selected := source_fourteen _ _ _ _ _ _ _ _ _ _ _ _ _
    prior.prior.forward.selected excluded
  exact ⟨prior,selected⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_ninth_fourteen_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    X rows base 53 9=4 ∧ H rows base 53 10=1 ∧
      H rows base 54 10=0 ∧ H rows base 55 10=1 ∧
      X rows base 57 8=14 ∧ H rows base 57 9=1 := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_ninth_fourteen_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨p.selected.1,p.selected.2.1,p.selected.2.2.1,p.selected.2.2.2.1,
    p.selected.2.2.2.2.2.2.2.1,p.selected.2.2.2.2.2.2.2.2.1⟩

#print axioms caps_phase65_thirteen_eight_ten_eight_ten_nine_excluded
#print axioms profile_fifteen_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_ninth_fourteen_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_ninth_fourteen_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoNinthFifteenClosed
