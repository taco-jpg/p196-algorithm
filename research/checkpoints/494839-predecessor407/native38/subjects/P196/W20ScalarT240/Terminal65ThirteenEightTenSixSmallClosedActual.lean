import P196.W20ScalarT240.Terminal69OneTwoSmallPositiveClosedActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixSmallActual

namespace W20ScalarT240.Terminal65ThirteenEightTenSixSmallClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase65_thirteen_eight_ten_six_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 5=[5,13,8,10,6])
    (upper65 : (rows.getD (base+65) []).getD 5 0≤11) : False := by
  obtain ⟨entry69,range69⟩ :=
    Terminal65ThirteenEightTenSixSmall.caps_phase65_thirteen_eight_ten_six_small_future69
      width rows hc base hb entry upper65
  exact Terminal69OneTwoSmallPositiveClosed.caps_phase69_one_two_small_positive_excluded
    width rows hc base hb entry69 range69

#print axioms caps_phase65_thirteen_eight_ten_six_small_excluded
end W20ScalarT240.Terminal65ThirteenEightTenSixSmallClosed
