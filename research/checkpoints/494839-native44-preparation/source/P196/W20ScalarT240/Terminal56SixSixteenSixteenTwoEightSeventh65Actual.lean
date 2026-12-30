import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSeventh65Algebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFourteenNextActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSeventh65
open Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenSixteenTwoEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoSeventh65Helper0" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.take_value)
private abbrev take_value := p196TwoSeventh65Helper0

elab "p196TwoSeventh65Helper1" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_bound)
private abbrev high_bound := p196TwoSeventh65Helper1

elab "p196TwoSeventh65Helper2" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.step_observed)
private abbrev step_observed := p196TwoSeventh65Helper2

elab "p196TwoSeventh65Helper3" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLateActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoEightLate.high_recurrence)
private abbrev high_recurrence := p196TwoSeventh65Helper3

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (f a b c d e : Fin 2) : Prop where
  width_eight : 8≤width
  fcut : f.val=H rows base 58 9
  acut : a.val=H rows base 61 8
  bcut : b.val=H rows base 62 8
  ccut : c.val=H rows base 63 8
  dcut : d.val=H rows base 64 8
  ecut : e.val=H rows base 65 7
  q61 : (Q rows base 61).take 8=[7,6,8,14,8,8,7,7+f.val]
  q62 : (Q rows base 62).take 8=[15,12,17,8,17,16,14,14+2*f.val+a.val]
  q63 : (Q rows base 63).take 8=[7,9,11,16,16,15,12,10+2*f.val+a.val]
  q64 : (Q rows base 64).take 8=[15,9,3,14,14,12,6,1+4*f.val+2*a.val+c.val]
  q65 : (Q rows base 65).take 7=[5,13,8,10,8,9,7+4*f.val+2*a.val+c.val]
  image61 : (Q rows base 62).take 8=
    (step 61 ((Q rows base 61).take 8) (H rows base 61 8)).take 8
  image62 : (Q rows base 63).take 8=
    (step 62 ((Q rows base 62).take 8) (H rows base 62 8)).take 8
  image63 : (Q rows base 64).take 8=
    (step 63 ((Q rows base 63).take 8) (H rows base 63 8)).take 8
  image64 : (Q rows base 65).take 7=
    (step 64 ((Q rows base 64).take 8) (H rows base 64 8)).take 7
  seventh : X rows base 65 6=7+4*f.val+2*a.val+c.val
  gate : (7+4*f.val+2*a.val+c.val+e.val)/10=1
  cut62 : H rows base 62 7=1
  cut64 : H rows base 64 7=0
  selected : Port f.val a.val c.val e.val
  range : 9≤X rows base 65 6 ∧ X rows base 65 6≤14

theorem caps_column_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : Terminal56SixSixteenSixteenTwoEightFourteenNext.OriginalProfile width rows base) :
    ∃ f a b c d e : Fin 2, ColumnProfile width rows base f a b c d e := by
  have hw11 : 11≤width := p.prior.prior.prior.prior.width_eleven
  have hw : 8≤width := le_trans (by decide : 8≤11) hw11
  let f : Fin 2 := ⟨H rows base 58 9,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 58 9 (by decide))⟩
  let a : Fin 2 := ⟨H rows base 61 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 61 8 (by decide))⟩
  let b : Fin 2 := ⟨H rows base 62 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 62 8 (by decide))⟩
  let c : Fin 2 := ⟨H rows base 63 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 63 8 (by decide))⟩
  let d : Fin 2 := ⟨H rows base 64 8,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 64 8 (by decide))⟩
  let e : Fin 2 := ⟨H rows base 65 7,
    Nat.lt_succ_of_le (high_bound width rows hc base hb 65 7 (by decide))⟩
  have q61 : (Q rows base 61).take 8=[7,6,8,14,8,8,7,7+f.val] := p.column.q61
  have image61 := step_observed width rows hc base hb 61 (by decide)
    8 (by decide) hw 8 (by decide)
  have image62 := step_observed width rows hc base hb 62 (by decide)
    8 (by decide) hw 8 (by decide)
  have image63 := step_observed width rows hc base hb 63 (by decide)
    8 (by decide) hw 8 (by decide)
  have image64 := step_observed width rows hc base hb 64 (by decide)
    8 (by decide) hw 7 (by decide)
  have literals := four_rows f a b c d
  have q62 : (Q rows base 62).take 8=[15,12,17,8,17,16,14,14+2*f.val+a.val] := by
    have h := image61
    rw [q61] at h
    exact h.trans literals.1
  have q63 : (Q rows base 63).take 8=[7,9,11,16,16,15,12,10+2*f.val+a.val] := by
    have h := image62
    rw [q62] at h
    exact h.trans literals.2.1
  have q64 : (Q rows base 64).take 8=[15,9,3,14,14,12,6,1+4*f.val+2*a.val+c.val] := by
    have h := image63
    rw [q63] at h
    exact h.trans literals.2.2.1
  have q65 : (Q rows base 65).take 7=[5,13,8,10,8,9,7+4*f.val+2*a.val+c.val] := by
    have h := image64
    rw [q64] at h
    exact h.trans literals.2.2.2
  have seventh := take_value _ _ 7 6 (by decide) q65
  change X rows base 65 6=7+4*f.val+2*a.val+c.val at seventh
  have cut65 : H rows base 65 6=1 := p.prior.selected.2.1
  have recurrence := high_recurrence width rows hc base hb 65 6 (by decide) (by omega)
  rw [cut65,seventh] at recurrence
  have gate : (7+4*f.val+2*a.val+c.val+e.val)/10=1 := recurrence.symm
  have value62 := take_value _ _ 8 7 (by decide) q62
  change X rows base 62 7=14+2*f.val+a.val at value62
  have value64 := take_value _ _ 8 7 (by decide) q64
  change X rows base 64 7=1+4*f.val+2*a.val+c.val at value64
  have rec62 := high_recurrence width rows hc base hb 62 7 (by decide) (by omega)
  have rec64 := high_recurrence width rows hc base hb 64 7 (by decide) (by omega)
  rw [value62] at rec62
  rw [value64] at rec64
  have carryPorts := old_cuts f a b c d
  have cut62 : H rows base 62 7=1 := rec62.trans carryPorts.1
  have cut64 : H rows base 64 7=0 := rec64.trans carryPorts.2
  have chosen := selected f a c e gate
  have range : 9≤X rows base 65 6 ∧ X rows base 65 6≤14 := by
    rw [seventh]
    exact value_bounds f a c e chosen
  exact ⟨f,a,b,c,d,e,hw,rfl,rfl,rfl,rfl,rfl,rfl,q61,q62,q63,q64,q65,
    image61,image62,image63,image64,seventh,gate,cut62,cut64,chosen,range⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightFourteenNext.OriginalProfile width rows base
  column : ∃ f a b c d e : Fin 2, ColumnProfile width rows base f a b c d e

theorem caps_phase56_six_sixteen_sixteen_two_eight_seventh65_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoEightFourteenNext.caps_phase56_six_sixteen_sixteen_two_eight_fourteen_next_profile
      width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨prior,caps_column_profile width rows hc base hb prior⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_seventh65_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) :
    9≤X rows base 65 6 ∧ X rows base 65 6≤14 ∧
      H rows base 62 7=1 ∧ H rows base 64 7=0 ∧
      X rows base 65 6=7+4*H rows base 58 9+2*H rows base 61 8+H rows base 63 8 ∧
      (H rows base 58 9=0 →
        H rows base 61 8=1 ∧
        X rows base 65 6=9+H rows base 63 8 ∧
        (H rows base 63 8=1 ∨ H rows base 65 7=1)) := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_seventh65_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  obtain ⟨f,a,b,c,d,e,col⟩ := p.column
  have formula : X rows base 65 6=
      7+4*H rows base 58 9+2*H rows base 61 8+H rows base 63 8 := by
    simpa only [col.fcut,col.acut,col.ccut] using col.seventh
  refine ⟨col.range.1,col.range.2,col.cut62,col.cut64,formula,?_⟩
  intro zero
  have port := col.selected
  rw [col.fcut,col.acut,col.ccut,col.ecut] at port
  simp only [Port] at port
  omega

#print axioms caps_column_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_seventh65_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_seventh65_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSeventh65
