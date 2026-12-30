import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenSixtyFiveActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixHighActual
import P196.W20ScalarT240.Terminal69OneTwoNoSixteenActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenHigh
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev X (rows : List (List Nat)) (base s i : Nat) : Nat := (Q rows base s).getD i 0
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSevenSixtyFive.OriginalProfile width rows base
  shared65 : Terminal65ThirteenEightTenSixHigh.ActualProfile width rows base
  ports : Terminal56SixSixteenSixteenTwoSevenSixtyFive.HighPorts rows base
  later69 : Terminal69OneTwoNoSixteen.ActualProfile rows base

theorem caps_phase56_six_sixteen_sixteen_two_seven_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixSixteenSixteenTwoSevenSixtyFive.caps_phase56_six_sixteen_sixteen_two_seven_sixty_five_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  have shared := Terminal65ThirteenEightTenSixHigh.caps_phase65_thirteen_eight_ten_six_high_profile
    width rows hc base hb prior.shared65.prior.q65
  have later := Terminal69OneTwoNoSixteen.caps_phase69_one_two_profile
    width rows hc base hb shared.q69
  exact ⟨prior,shared,prior.high65 shared.cut65_one,later⟩

theorem caps_phase56_six_sixteen_sixteen_two_seven_high_entry65
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)
    (hTwo : X rows base 55 6=2) (hSeven : X rows base 61 5=7) :
    (Q rows base 65).take 6=[5,13,8,10,6,9] ∧
      H rows base 65 5=1 ∧ H rows base 65 6=1 ∧
      (Q rows base 69).take 4=[12,10,1,2] ∧ X rows base 73 2∈[13,15] := by
  have p := caps_phase56_six_sixteen_sixteen_two_seven_high_profile
    width rows hc base hb h56 h16 hSixteen hTwo hSeven
  exact ⟨p.ports.q65,p.shared65.cut65_one,p.ports.cut65_six,p.shared65.q69,p.later69.third73⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_seven_high_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_seven_high_entry65
end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenHigh
