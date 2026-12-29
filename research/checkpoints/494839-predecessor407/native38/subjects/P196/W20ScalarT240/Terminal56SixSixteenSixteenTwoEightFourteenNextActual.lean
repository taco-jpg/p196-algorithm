import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFourteenNextAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSixtyNineActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFourteenNext
open Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoFourteenNextHelper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.take_value)
private abbrev take_value := p196TwoFourteenNextHelper0

elab "p196TwoFourteenNextHelper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.value_bound)
private abbrev value_bound := p196TwoFourteenNextHelper1

elab "p196TwoFourteenNextHelper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_bound)
private abbrev high_bound := p196TwoFourteenNextHelper2

elab "p196TwoFourteenNextHelper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.extend_observed)
private abbrev extend_observed := p196TwoFourteenNextHelper3

elab "p196TwoFourteenNextHelper4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.step_observed)
private abbrev step_observed := p196TwoFourteenNextHelper4

elab "p196TwoFourteenNextHelper5" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_recurrence)
private abbrev high_recurrence := p196TwoFourteenNextHelper5

structure ColumnProfile (rows : List (List Nat)) (base : Nat) : Prop where
  q55 : (Q rows base 55).take 11=[7,6,3,5,8,8,2,10,8,7,X rows base 55 10]
  q56 : (Q rows base 56).take 11=[14,12,6,10,16,16,5,0,17,15,X rows base 56 10]
  q57 : (Q rows base 57).take 10=[8,9,7,8,14,12,5,8,14,X rows base 57 9]
  q58 : (Q rows base 58).take 10=[16,18,14,17,9,5,11,17,9,X rows base 58 9]
  q59 : (Q rows base 59).take 10=
    [15,16,14,13,7,15,7,10,7+H rows base 58 9,X rows base 59 9]
  image55 : X rows base 56 10=
    (X rows base 55 10)%10+(X rows base 55 10+H rows base 55 11)%10
  image56 : X rows base 57 9=
    (X rows base 56 10+1)%10+(15+(X rows base 56 10+H rows base 56 11)/10)%10
  image57 : X rows base 58 9=
    (X rows base 57 9+1)%10+(X rows base 57 9+H rows base 57 10)%10
  image58 : X rows base 59 9=
    (X rows base 58 9+1)%10+(9+(X rows base 58 9+H rows base 58 10)/10)%10
  gate55 : (X rows base 55 10+H rows base 55 11)/10=1
  gate57 : (X rows base 57 9+H rows base 57 10)/10=1
  carry58 : H rows base 58 9=(X rows base 58 9+H rows base 58 10)/10
  carry59 : H rows base 59 9=(X rows base 59 9+H rows base 59 10)/10
  upper56 : X rows base 56 10≤17
  range57 : 9≤X rows base 57 9 ∧ X rows base 57 9≤14
  upper58 : X rows base 58 9≤10
  opposite : H rows base 58 9+H rows base 59 9=1
  q60 : (Q rows base 60).take 9=[11,14,10,7,16,10,16,0,16+H rows base 58 9]
  q61 : (Q rows base 61).take 8=[7,6,8,14,8,8,7,7+H rows base 58 9]

theorem caps_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal56SixSixteenSixteenTwoNinthFifteenClosed.OriginalProfile width rows base) :
    ColumnProfile rows base := by
  have hw : 11≤width := p.prior.prior.width_eleven
  have hw10 : 10≤width := by omega
  have old := p.prior.prior.forward
  have chosen := p.selected
  rcases chosen with ⟨x53,c53,c54,c55,x54,x55,x56,x57,c57,x58,x59⟩
  have q55old : (Q rows base 55).take 10=[7,6,3,5,8,8,2,10,8,7] := by
    simpa only [x55] using old.q55
  have q56old : (Q rows base 56).take 10=[14,12,6,10,16,16,5,0,17,15] := by
    simpa only [x56] using old.q56
  have q57old : (Q rows base 57).take 9=[8,9,7,8,14,12,5,8,14] := by
    simpa only [x57] using old.q57
  have q58old : (Q rows base 58).take 9=[16,18,14,17,9,5,11,17,9] := by
    simpa only [x58] using old.q58
  have q59old : (Q rows base 59).take 9=[15,16,14,13,7,15,7,10,7+H rows base 58 9] := by
    simpa only [x59] using old.q59
  have q55 : (Q rows base 55).take 11=[7,6,3,5,8,8,2,10,8,7,X rows base 55 10] :=
    extend_observed width rows hc base hb 55 10 (by decide) hw _ q55old
  have q56 : (Q rows base 56).take 11=[14,12,6,10,16,16,5,0,17,15,X rows base 56 10] :=
    extend_observed width rows hc base hb 56 10 (by decide) hw _ q56old
  have q57 : (Q rows base 57).take 10=[8,9,7,8,14,12,5,8,14,X rows base 57 9] :=
    extend_observed width rows hc base hb 57 9 (by decide) hw10 _ q57old
  have q58 : (Q rows base 58).take 10=[16,18,14,17,9,5,11,17,9,X rows base 58 9] :=
    extend_observed width rows hc base hb 58 9 (by decide) hw10 _ q58old
  have q59 : (Q rows base 59).take 10=
      [15,16,14,13,7,15,7,10,7+H rows base 58 9,X rows base 59 9] :=
    extend_observed width rows hc base hb 59 9 (by decide) hw10 _ q59old
  have s55 := step_observed width rows hc base hb 55 (by decide)
    11 (by decide) hw 11 (by decide)
  rw [q55] at s55
  have value56 := take_value _ _ 11 10 (by decide) s55
  have image55 : X rows base 56 10=
      (X rows base 55 10)%10+(X rows base 55 10+H rows base 55 11)%10 :=
    value56.trans (coordinate55 _ _)
  have s56 := step_observed width rows hc base hb 56 (by decide)
    11 (by decide) hw 10 (by decide)
  rw [q56] at s56
  have value57 := take_value _ _ 10 9 (by decide) s56
  have image56 : X rows base 57 9=
      (X rows base 56 10+1)%10+(15+(X rows base 56 10+H rows base 56 11)/10)%10 :=
    value57.trans (coordinate56 _ _)
  have s57 := step_observed width rows hc base hb 57 (by decide)
    10 (by decide) hw10 10 (by decide)
  rw [q57] at s57
  have value58 := take_value _ _ 10 9 (by decide) s57
  have image57 : X rows base 58 9=
      (X rows base 57 9+1)%10+(X rows base 57 9+H rows base 57 10)%10 :=
    value58.trans (coordinate57 _ _)
  have s58 := step_observed width rows hc base hb 58 (by decide)
    10 (by decide) hw10 10 (by decide)
  rw [q58] at s58
  have value59 := take_value _ _ 10 9 (by decide) s58
  have image58 : X rows base 59 9=
      (X rows base 58 9+1)%10+(9+(X rows base 58 9+H rows base 58 10)/10)%10 :=
    value59.trans (coordinate58 _ _)
  have rec55 := high_recurrence width rows hc base hb 55 10 (by decide) (by omega)
  have gate55 : (X rows base 55 10+H rows base 55 11)/10=1 :=
    rec55.symm.trans c55
  have upper56 : X rows base 56 10≤17 := by
    rw [image55]
    exact source_upper _ _
      (value_bound width rows hc base hb 55 10 (by decide))
      (high_bound width rows hc base hb 55 11 (by decide)) gate55
  have upper57 : X rows base 57 9≤14 := by
    rw [image56]
    exact target_upper _ _ upper56 (high_bound width rows hc base hb 56 11 (by decide))
  have rec57 := high_recurrence width rows hc base hb 57 9 (by decide) (by omega)
  have gate57 : (X rows base 57 9+H rows base 57 10)/10=1 :=
    rec57.symm.trans c57
  have lower57 : 9≤X rows base 57 9 := by
    have h := high_bound width rows hc base hb 57 10 (by decide)
    omega
  have upper58 : X rows base 58 9≤10 := by
    rw [image57]
    exact next58_upper _ _ upper57 (high_bound width rows hc base hb 57 10 (by decide)) gate57
  have rec58 := high_recurrence width rows hc base hb 58 9 (by decide) (by omega)
  have rec59 := high_recurrence width rows hc base hb 59 9 (by decide) (by omega)
  have notBoth : ¬(H rows base 58 9=1 ∧ H rows base 59 9=1) := by
    rintro ⟨one58,one59⟩
    exact both_high_excluded (X rows base 58 9) (H rows base 58 10)
      (X rows base 59 9) (H rows base 59 10) upper58
      (high_bound width rows hc base hb 58 10 (by decide))
      (high_bound width rows hc base hb 59 10 (by decide))
      (rec58.symm.trans one58) image58 (rec59.symm.trans one59)
  have opposite : H rows base 58 9+H rows base 59 9=1 := by
    have zero := p.prior.late.fourteen_port x57
    have h58 := high_bound width rows hc base hb 58 9 (by decide)
    have h59 := high_bound width rows hc base hb 59 9 (by decide)
    omega
  have image60 := p.prior.late.next60
  change X rows base 60 8=(X rows base 59 8+1)%10+
    (X rows base 59 8+H rows base 59 9)%10 at image60
  rw [x59] at image60
  have image61 := p.prior.late.next61
  change X rows base 61 7=(X rows base 60 8)%10+
    ((X rows base 60 8+H rows base 60 9)/10)%10 at image61
  have later := future_eighth (H rows base 58 9) (H rows base 59 9)
    (H rows base 60 9) (X rows base 60 8) (X rows base 61 7)
    (high_bound width rows hc base hb 58 9 (by decide))
    (high_bound width rows hc base hb 59 9 (by decide))
    (high_bound width rows hc base hb 60 9 (by decide))
    opposite image60 image61
  have q60 : (Q rows base 60).take 9=[11,14,10,7,16,10,16,0,16+H rows base 58 9] := by
    simpa only [later.1] using p.prior.late.q60
  have q61 : (Q rows base 61).take 8=[7,6,8,14,8,8,7,7+H rows base 58 9] := by
    simpa only [later.2] using p.prior.late.q61
  exact ⟨q55,q56,q57,q58,q59,image55,image56,image57,image58,
    gate55,gate57,rec58,rec59,upper56,⟨lower57,upper57⟩,upper58,opposite,q60,q61⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightSixtyNine.OriginalProfile width rows base
  column : ColumnProfile rows base

theorem caps_phase56_six_sixteen_sixteen_two_eight_fourteen_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoEightSixtyNine.caps_phase56_six_sixteen_sixteen_two_eight_sixty_nine_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨prior,caps_column_profile width rows hc base hb prior.prior⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_fourteen_next_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    9≤X rows base 57 9 ∧ X rows base 57 9≤14 ∧
      H rows base 58 9+H rows base 59 9=1 ∧
      (Q rows base 61).take 8=[7,6,8,14,8,8,7,7+H rows base 58 9] := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_fourteen_next_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨p.column.range57.1,p.column.range57.2,p.column.opposite,p.column.q61⟩

#print axioms caps_column_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_fourteen_next_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_fourteen_next_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFourteenNext
