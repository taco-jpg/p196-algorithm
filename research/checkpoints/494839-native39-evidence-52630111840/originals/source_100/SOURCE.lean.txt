import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFutureActual
import P196.W20ScalarT240.Terminal60SixNineClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenSixClosed
set_option autoImplicit false
set_option Elab.async false

theorem caps_phase56_six_sixteen_sixteen_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSix : (rows.getD (base+55) []).getD 6 0=6) : False := by
  have q := Terminal56SixSixteenSixteenFiveSixFuture.caps_phase56_six_sixteen_sixteen_six_future_profile
    width rows hc base hb h56 h16 hSixteen hSix
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history,_⟩ := q.prior
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) history.columns.boundary.width_eight
  exact Terminal60SixNineClosed.caps_phase60_six_nine_zero_excluded
    width rows hc base hb hw7 q.q60 q.cut60_six

#print axioms caps_phase56_six_sixteen_sixteen_six_excluded
end W20ScalarT240.Terminal56SixSixteenSixteenSixClosed
