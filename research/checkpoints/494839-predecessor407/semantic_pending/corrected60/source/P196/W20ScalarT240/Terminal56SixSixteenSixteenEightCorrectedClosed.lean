import P196.W20ScalarT240.Terminal60SixNineClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightCorrectedSixtyFiveActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightCorrectedClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Unchanged original-eight caller, using only the corrected6+H
future and its new generic61 continuation. -/
theorem caps_phase56_six_sixteen_sixteen_eight_corrected_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) : False := by
  obtain ⟨F,G,H,x,a,b,c,d,p⟩ :=
    Terminal56SixSixteenSixteenEightCorrectedSixtyFive.caps_phase56_six_sixteen_sixteen_eight_corrected_sixty_five_profile
      width rows hc base hb h56 h16 hSixteen hEight
  have hw7 : 7≤width :=
    Nat.le_trans (by decide : 7≤8) p.prior.width_eight
  exact Terminal60SixNineClosed.caps_phase60_six_nine_zero_excluded
    width rows hc base hb hw7 p.prior.q60 p.cut60_six

#print axioms caps_phase56_six_sixteen_sixteen_eight_corrected_excluded
end W20ScalarT240.Terminal56SixSixteenSixteenEightCorrectedClosed
