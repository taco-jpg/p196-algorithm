import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSeventyThreeActual
import P196.W20ScalarT240.Terminal73FifteenSelectedClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase56_six_sixteen_sixteen_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) : False := by
  have p :=
    Terminal56SixSixteenSixteenEightSeventyThree.caps_phase56_six_sixteen_sixteen_eight_seventy_three_profile
      width rows hc base hb h56 h16 hSixteen hEight
  exact Terminal73FifteenSelectedClosed.caps_phase73_fifteen_selected_excluded
    width rows hc base hb p.q73 p.fourth73

#print axioms caps_phase56_six_sixteen_sixteen_eight_excluded
end W20ScalarT240.Terminal56SixSixteenSixteenEightClosed
