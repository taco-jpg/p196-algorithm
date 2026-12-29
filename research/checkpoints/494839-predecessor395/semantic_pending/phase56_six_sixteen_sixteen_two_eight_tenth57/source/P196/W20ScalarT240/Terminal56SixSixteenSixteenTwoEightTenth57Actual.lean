import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth57Algebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSeventh65Actual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth57
open Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoTenth57Helper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.take_value)
private abbrev take_value := p196TwoTenth57Helper0

elab "p196TwoTenth57Helper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_bound)
private abbrev high_bound := p196TwoTenth57Helper1

elab "p196TwoTenth57Helper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.extend_observed)
private abbrev extend_observed := p196TwoTenth57Helper2

elab "p196TwoTenth57Helper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.step_observed)
private abbrev step_observed := p196TwoTenth57Helper3

elab "p196TwoTenth57Helper4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_recurrence)
private abbrev high_recurrence := p196TwoTenth57Helper4

structure ColumnProfile (rows : List (List Nat)) (base : Nat) : Prop where
  q60 : (Q rows base 60).take 10=
    [11,14,10,7,16,10,16,0,16+H rows base 58 9,X rows base 60 9]
  q61 : (Q rows base 61).take 9=
    [7,6,8,14,8,8,7,7+H rows base 58 9,X rows base 61 8]
  image59 : (Q rows base 60).take 10=
    (step 59 ((Q rows base 59).take 10) (H rows base 59 10)).take 10
  image60 : (Q rows base 61).take 9=
    (step 60 ((Q rows base 60).take 10) (H rows base 60 10)).take 9
  next60 : X rows base 60 9=
    (X rows base 59 9)%10+(X rows base 59 9+H rows base 59 10)%10
  next61 : X rows base 61 8=
    (X rows base 60 9+1)%10+
      (16+H rows base 58 9+(X rows base 60 9+H rows base 60 10)/10)%10
  carry61 : H rows base 61 8=(X rows base 61 8+H rows base 61 9)/10
  low_port : H rows base 58 9=0 →
    10≤X rows base 57 9 ∧ X rows base 57 9≤13
  high_port : H rows base 58 9=1 →
    X rows base 57 9=14 ∧
      X rows base 61 8=8+2*H rows base 57 10+H rows base 59 10
  range57 : 10≤X rows base 57 9 ∧ X rows base 57 9≤14
  fourteen_iff : X rows base 57 9=14 ↔ H rows base 58 9=1

theorem caps_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal56SixSixteenSixteenTwoEightSeventh65.OriginalProfile width rows base) :
    ColumnProfile rows base := by
  have hw11 : 11≤width := p.prior.prior.prior.prior.prior.width_eleven
  have hw10 : 10≤width := by omega
  have hw9 : 9≤width := by omega
  have earlier := p.prior.column
  have q60 : (Q rows base 60).take 10=
      [11,14,10,7,16,10,16,0,16+H rows base 58 9,X rows base 60 9] :=
    extend_observed width rows hc base hb 60 9 (by decide) hw10 _ earlier.q60
  have q61 : (Q rows base 61).take 9=
      [7,6,8,14,8,8,7,7+H rows base 58 9,X rows base 61 8] :=
    extend_observed width rows hc base hb 61 8 (by decide) hw9 _ earlier.q61
  have image59 := step_observed width rows hc base hb 59 (by decide)
    10 (by decide) hw10 10 (by decide)
  have image60 := step_observed width rows hc base hb 60 (by decide)
    10 (by decide) hw10 9 (by decide)
  have next60 : X rows base 60 9=
      (X rows base 59 9)%10+(X rows base 59 9+H rows base 59 10)%10 := by
    have h := image59
    rw [earlier.q59] at h
    have value := take_value _ _ 10 9 (by decide) h
    exact value.trans (coordinate59 _ _ _
      (high_bound width rows hc base hb 58 9 (by decide)))
  have next61 : X rows base 61 8=
      (X rows base 60 9+1)%10+
        (16+H rows base 58 9+(X rows base 60 9+H rows base 60 10)/10)%10 := by
    have h := image60
    rw [q60] at h
    have value := take_value _ _ 9 8 (by decide) h
    exact value.trans (coordinate60 _ _ _
      (high_bound width rows hc base hb 58 9 (by decide)))
  have carry61 := high_recurrence width rows hc base hb 61 8 (by decide) (by omega)
  have earlier59 : X rows base 59 9=
      (X rows base 58 9+1)%10+(9+H rows base 58 9)%10 := by
    have h := earlier.image58
    rw [← earlier.carry58] at h
    exact h
  obtain ⟨f,a,b,c,d,e,ports⟩ := p.column
  have low61 : H rows base 58 9=0 → H rows base 61 8=1 := by
    intro zero
    have chosen := ports.selected
    rw [ports.fcut,ports.acut,ports.ccut,ports.ecut] at chosen
    simp only [Terminal56SixSixteenSixteenTwoEightSeventh65.Port] at chosen
    omega
  have lowPort : H rows base 58 9=0 →
      10≤X rows base 57 9 ∧ X rows base 57 9≤13 := by
    intro zero
    have one59 : H rows base 59 9=1 := by
      have h := earlier.opposite
      omega
    have one61 := low61 zero
    have gate58 := earlier.carry58.symm.trans zero
    have gate59 := earlier.carry59.symm.trans one59
    have gate61 := carry61.symm.trans one61
    have later59 := earlier59
    have later61 := next61
    rw [zero] at later59 later61
    change X rows base 59 9=(X rows base 58 9+1)%10+9 at later59
    change X rows base 61 8=(X rows base 60 9+1)%10+
      (16+(X rows base 60 9+H rows base 60 10)/10)%10 at later61
    exact low_source (X rows base 57 9) (H rows base 57 10)
      (H rows base 58 10) (H rows base 59 10) (H rows base 60 10)
      (H rows base 61 9) (X rows base 58 9) (X rows base 59 9)
      (X rows base 60 9) (X rows base 61 8)
      earlier.range57.1 earlier.range57.2
      (high_bound width rows hc base hb 57 10 (by decide))
      (high_bound width rows hc base hb 58 10 (by decide))
      (high_bound width rows hc base hb 59 10 (by decide))
      (high_bound width rows hc base hb 60 10 (by decide))
      (high_bound width rows hc base hb 61 9 (by decide))
      earlier.gate57 earlier.image57 gate58 later59 gate59 next60 later61 gate61
  have highPort : H rows base 58 9=1 →
      X rows base 57 9=14 ∧
        X rows base 61 8=8+2*H rows base 57 10+H rows base 59 10 := by
    intro one
    have gate58 := earlier.carry58.symm.trans one
    have r14 := high_source (X rows base 57 9) (H rows base 57 10)
      (H rows base 58 10) (X rows base 58 9)
      earlier.range57.2
      (high_bound width rows hc base hb 57 10 (by decide))
      (high_bound width rows hc base hb 58 10 (by decide))
      earlier.gate57 earlier.image57 gate58
    have later58 := earlier.image57
    have later59 := earlier59
    have later61 := next61
    rw [r14] at later58
    rw [one] at later59 later61
    change X rows base 59 9=(X rows base 58 9+1)%10 at later59
    change X rows base 61 8=(X rows base 60 9+1)%10+
      (17+(X rows base 60 9+H rows base 60 10)/10)%10 at later61
    have future := high_future (H rows base 57 10) (H rows base 59 10)
      (H rows base 60 10) (X rows base 58 9) (X rows base 59 9)
      (X rows base 60 9) (X rows base 61 8)
      (high_bound width rows hc base hb 57 10 (by decide))
      (high_bound width rows hc base hb 59 10 (by decide))
      (high_bound width rows hc base hb 60 10 (by decide))
      later58 later59 next60 later61
    exact ⟨r14,future⟩
  have bit58 := high_bound width rows hc base hb 58 9 (by decide)
  have range57 : 10≤X rows base 57 9 ∧ X rows base 57 9≤14 := by
    have cases : H rows base 58 9=0 ∨ H rows base 58 9=1 := by omega
    rcases cases with zero | one
    · have h := lowPort zero
      omega
    · have h := (highPort one).1
      omega
  have fourteen : X rows base 57 9=14 ↔ H rows base 58 9=1 := by
    constructor
    · intro r14
      have cases : H rows base 58 9=0 ∨ H rows base 58 9=1 := by omega
      rcases cases with zero | one
      · have h := lowPort zero
        omega
      · exact one
    · intro one
      exact (highPort one).1
  exact ⟨q60,q61,image59,image60,next60,next61,carry61,
    lowPort,highPort,range57,fourteen⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightSeventh65.OriginalProfile width rows base
  column : ColumnProfile rows base

theorem caps_phase56_six_sixteen_sixteen_two_eight_tenth57_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoEightSeventh65.caps_phase56_six_sixteen_sixteen_two_eight_seventh65_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨prior,caps_column_profile width rows hc base hb prior⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_tenth57_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    10≤X rows base 57 9 ∧ X rows base 57 9≤14 ∧
      (X rows base 57 9=14 ↔ H rows base 58 9=1) ∧
      (H rows base 58 9=1 →
        X rows base 61 8=8+2*H rows base 57 10+H rows base 59 10) := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_tenth57_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨p.column.range57.1,p.column.range57.2,p.column.fourteen_iff,
    fun one => (p.column.high_port one).2⟩

#print axioms caps_column_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_tenth57_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_tenth57_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth57
