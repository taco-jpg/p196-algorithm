import P196.W20ScalarT240.Terminal56SixSevenSixtyFiveActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenSmallClosedActual
import P196.W20ScalarT240.Terminal53RemainingReturnActual

namespace W20ScalarT240.Terminal56SixClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase56_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+56) []).take 3=[14,12,6]) : False := by
  have history := Terminal56SixSevenSixtyFive.caps_phase56_six_seven_sixtyfive_profile
    width rows hc base hb entry
  obtain ⟨m,n,l,z,v,b,c,d,A,B,C,D,p⟩ := history.future
  exact Terminal65ThirteenEightTenSevenSmallClosed.profile_excluded
    width rows hc base hb m n l z v b c d A B C D p

theorem caps_phase56_fifteen_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+56) []).take 3=[14,12,15] := by
  rcases Terminal53RemainingReturn.caps_phase56_six_or_fifteen_prefix
    width rows hc base hb with six | fifteen
  · exact False.elim (caps_phase56_six_excluded width rows hc base hb six)
  · exact fifteen

#print axioms caps_phase56_six_excluded
#print axioms caps_phase56_fifteen_prefix
end W20ScalarT240.Terminal56SixClosed
