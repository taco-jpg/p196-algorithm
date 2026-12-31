import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenFutureActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixNineBoundaryActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenBoundary
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenTwelveSixteenThirteenFuture.ActualProfile width rows base
  boundary : Terminal65ThirteenEightFourteenSixNineBoundary.ActualProfile width rows base

theorem caps_phase56_six_sixteen_twelve_sixteen_thirteen_boundary_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    ActualProfile width rows base := by
  have prior :=
    Terminal56SixSixteenTwelveSixteenThirteenFuture.caps_phase56_six_sixteen_twelve_sixteen_thirteen_future_profile
      width rows hc base hb h56 h16 h12 h61
  obtain ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,next⟩ := prior.prior
  have boundary :=
    Terminal65ThirteenEightFourteenSixNineBoundary.caps_phase65_thirteen_eight_fourteen_six_nine_boundary_profile
      width rows hc base hb next.q65
  exact { prior := prior, boundary := boundary }

theorem caps_phase56_six_sixteen_twelve_sixteen_next_base_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    (rows.getD (base+69) []).take 5=[12,10,1,2,3] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6=1 ∧
    (rows.getD (base+73) []).take 4=[11,12,14,8] ∧
    (rows.getD ((base+80)%240) []).take 3=[17,3,1] := by
  have p := caps_phase56_six_sixteen_twelve_sixteen_thirteen_boundary_profile
    width rows hc base hb h56 h16 h12 h61
  exact ⟨p.boundary.q69,p.boundary.cut65six,p.boundary.q73,p.boundary.qnext⟩

#print axioms caps_phase56_six_sixteen_twelve_sixteen_thirteen_boundary_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_next_base_ports
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenBoundary
