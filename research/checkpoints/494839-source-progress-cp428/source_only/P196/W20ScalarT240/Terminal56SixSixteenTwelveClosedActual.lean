import P196.W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenClosedActual
import P196.W20ScalarT240.Terminal76EighteenLowTailClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveClosed
set_option autoImplicit false
set_option Elab.async false

theorem caps_phase56_six_sixteen_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) : False := by
  have choices :=
    Terminal56SixSixteenTwelveFourteenClosed.caps_phase56_six_sixteen_twelve_two_fifths61
      width rows hc base hb h56 h16 h12
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with fifteen | sixteen
  · exact Terminal56SixSixteenTwelveFifteenClosed.caps_phase56_six_sixteen_twelve_fifteen_excluded
      width rows hc base hb h56 h16 h12 fifteen
  · exact Terminal76EighteenLowTailClosed.caps_phase56_six_sixteen_twelve_sixteen_excluded
      width rows hc base hb h56 h16 h12 sixteen

#print axioms caps_phase56_six_sixteen_twelve_excluded
end W20ScalarT240.Terminal56SixSixteenTwelveClosed
