import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneHighClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenHighActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSixHigh
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEightClosed.OriginalProfile width rows base
  branches :
    ((rows.getD (base+61) []).getD 5 0=1 ∧
      Terminal56SixSixteenSixteenTwoOneHighClosed.OriginalProfile width rows base) ∨
    ((rows.getD (base+61) []).getD 5 0=7 ∧
      Terminal56SixSixteenSixteenTwoSevenHigh.OriginalProfile width rows base)
  shared65 : Terminal65ThirteenEightTenSixHigh.ActualProfile width rows base
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,6]
  sixth65 : (rows.getD (base+65) []).getD 5 0∈[9,10,11]

theorem caps_phase56_six_sixteen_sixteen_two_six_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_remaining_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  have allowed : (rows.getD (base+61) []).getD 5 0=1 ∨
      (rows.getD (base+61) []).getD 5 0=7 :=
    (Terminal56SixSixteenSixteenTwoEightClosed.residual_values _ _ _ _ prior.selected).1
  rcases allowed with one | seven
  · have p := Terminal56SixSixteenSixteenTwoOneHighClosed.caps_phase56_six_sixteen_sixteen_two_one_high_profile
      width rows hc base hb h56 h16 hSixteen hTwo one
    exact {
      prior := prior
      branches := Or.inl ⟨one,p⟩
      shared65 := p.high65
      q65 := p.high65.prior.prior.q65
      sixth65 := p.sixth65 }
  · have p := Terminal56SixSixteenSixteenTwoSevenHigh.caps_phase56_six_sixteen_sixteen_two_seven_high_profile
      width rows hc base hb h56 h16 hSixteen hTwo seven
    have nine : (rows.getD (base+65) []).getD 5 0=9 := p.ports.sixth65
    have domain : (rows.getD (base+65) []).getD 5 0∈[9,10,11] := by
      rw [nine]
      exact List.mem_cons.mpr (Or.inl rfl)
    exact {
      prior := prior
      branches := Or.inr ⟨seven,p⟩
      shared65 := p.shared65
      q65 := p.shared65.prior.prior.q65
      sixth65 := domain }

theorem caps_phase56_six_sixteen_sixteen_two_bounded_entry65
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    (rows.getD (base+65) []).take 5=[5,13,8,10,6] ∧
    (rows.getD (base+65) []).getD 5 0≤11 := by
  have p := caps_phase56_six_sixteen_sixteen_two_six_high_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  have domain := p.sixth65
  simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
  exact ⟨p.q65,by omega⟩

theorem caps_phase56_six_sixteen_sixteen_two_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    ((rows.getD (base+61) []).getD 5 0=1 ∨ (rows.getD (base+61) []).getD 5 0=7) ∧
    (rows.getD (base+65) []).getD 5 0∈[9,10,11] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 ∧
    (rows.getD (base+69) []).take 4=[12,10,1,2] := by
  have p := caps_phase56_six_sixteen_sixteen_two_six_high_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  have allowed := (Terminal56SixSixteenSixteenTwoEightClosed.residual_values
    _ _ _ _ p.prior.selected).1
  exact ⟨allowed,p.sixth65,p.shared65.cut65_one,p.shared65.q69⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_six_high_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_bounded_entry65
#print axioms caps_phase56_six_sixteen_sixteen_two_high_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoSixHigh
