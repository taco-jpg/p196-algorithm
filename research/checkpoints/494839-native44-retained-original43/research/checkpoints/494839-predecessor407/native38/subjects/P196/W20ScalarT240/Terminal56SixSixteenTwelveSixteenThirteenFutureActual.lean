import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNextActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixNineFutureActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ j : Fin 2, ∃ w : Fin 19, ∃ a b c d e f g h k B C D : Fin 2,
    Terminal56SixSixteenTwelveSixteenThirteenNext.ActualProfile
      width rows base j w a b c d e f g h k B C D
  future : ∃ a b c d e f g h : Fin 2,
    Terminal65ThirteenEightFourteenSixNineFuture.ActualProfile
      width rows base a b c d e f g h
  q73three : (rows.getD (base+73) []).take 3=[11,12,14]

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    ActualProfile width rows base := by
  obtain ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,prior⟩ :=
    Terminal56SixSixteenTwelveSixteenThirteenNext.caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
      width rows hc base hb h56 h16 h12 h61
  obtain ⟨a65,b66,c67,d68,e69,f70,g71,h72,future⟩ :=
    Terminal65ThirteenEightFourteenSixNineFuture.caps_phase65_thirteen_eight_fourteen_six_nine_profile
      width rows hc base hb prior.q65
  exact {
    prior := ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,prior⟩
    future := ⟨a65,b66,c67,d68,e69,f70,g71,h72,future⟩
    q73three := future.q73three }

theorem caps_phase56_six_sixteen_twelve_sixteen_phase73_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    (rows.getD (base+73) []).take 3=[11,12,14] ∧
    5≤(rows.getD (base+73) []).getD 3 0 ∧
    (rows.getD (base+73) []).getD 3 0≤14 := by
  have p := caps_phase56_six_sixteen_twelve_sixteen_thirteen_future_profile
    width rows hc base hb h56 h16 h12 h61
  obtain ⟨a,b,c,d,e,f,g,h,future⟩ := p.future
  exact ⟨p.q73three,future.fourth73_lower,future.fourth73_upper⟩

#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_future_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_phase73_ports
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenFuture
