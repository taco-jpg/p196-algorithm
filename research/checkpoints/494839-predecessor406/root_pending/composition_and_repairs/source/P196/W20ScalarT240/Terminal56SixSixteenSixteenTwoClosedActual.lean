import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixHighActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixSmallClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase56_six_sixteen_sixteen_two_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) : False := by
  obtain ⟨entry65,upper65⟩ :=
    Terminal56SixSixteenSixteenTwoSixHigh.caps_phase56_six_sixteen_sixteen_two_bounded_entry65
      width rows hc base hb h56 h16 hSixteen hTwo
  exact Terminal65ThirteenEightTenSixSmallClosed.caps_phase65_thirteen_eight_ten_six_small_excluded
    width rows hc base hb entry65 upper65

#print axioms caps_phase56_six_sixteen_sixteen_two_excluded
end W20ScalarT240.Terminal56SixSixteenSixteenTwoClosed
