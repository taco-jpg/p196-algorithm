import P196.W20ScalarT240.Terminal65FifteenFourthActual
import P196.W20ScalarT240.Terminal57EightFifthLowSourceProjection
import P196.W20ScalarT240.Terminal56SixSixteenEightClosed
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal56SixSixteenLowFutureClosed
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The actual low future closes under the original caller. -/
theorem caps_phase56_six_sixteen_high_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+61) []).getD 2 0=8 ∧
    (rows.getD (base+65) []).getD 1 0=13 := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal57EightFifth.caps_phase56_six_sixteen_future_profile
      width rows hc base hb h56 hvalue
  rcases p.port.2 with high | low
  · exact ⟨high.1,high.2.2.2.1⟩
  · exact (Terminal65FifteenFourth.caps_phase65_fifteen_excluded
      width rows hc base hb low.2.2.2.1).elim

theorem caps_phase56_six_sixteen_thirteen_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16)
    (hsix : (rows.getD (base+56) []).getD 5 0=13 ∨
      (rows.getD (base+56) []).getD 5 0=15) : False := by
  have future := Terminal57EightFifthLowSource.caps_phase56_six_sixteen_thirteen_fifteen_future
    width rows hc base hb h56 hvalue hsix
  exact Terminal65FifteenFourth.caps_phase65_fifteen_excluded
    width rows hc base hb future.2

theorem caps_phase56_six_sixteen_four_sixths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+56) []).getD 5 0∈[11,12,16,17] := by
  have values := Terminal56SixSixteenEightClosed.caps_phase56_six_sixteen_six_sixths
    width rows hc base hb h56 hvalue
  have no13 : (rows.getD (base+56) []).getD 5 0≠13 :=
    fun h => caps_phase56_six_sixteen_thirteen_fifteen_excluded
      width rows hc base hb h56 hvalue (Or.inl h)
  have no15 : (rows.getD (base+56) []).getD 5 0≠15 :=
    fun h => caps_phase56_six_sixteen_thirteen_fifteen_excluded
      width rows hc base hb h56 hvalue (Or.inr h)
  simpa only [List.mem_cons,List.not_mem_nil,or_false,no13,no15,false_or] using values

/-- The complete accepted high profile survives; its caller no longer assumes
the actual61 third value. All old actual history is retained. -/
theorem caps_phase56_six_sixteen_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    ∃ (w x : Fin 19) (a b c d k : Fin 2),
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k := by
  have high := caps_phase56_six_sixteen_high_future width rows hc base hb h56 hvalue
  exact Terminal61EightHighFifth.caps_phase56_six_sixteen_high61_profile
    width rows hc base hb h56 hvalue high.1

theorem caps_phase56_six_sixteen_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+61) []).getD 3 0∈[13,14,16] ∧
    (rows.getD (base+65) []).getD 2 0∈[6,7,8] := by
  have high := caps_phase56_six_sixteen_high_future width rows hc base hb h56 hvalue
  exact Terminal61EightHighFifth.caps_phase56_six_sixteen_high61_values
    width rows hc base hb h56 hvalue high.1

#print axioms caps_phase56_six_sixteen_high_future
#print axioms caps_phase56_six_sixteen_thirteen_fifteen_excluded
#print axioms caps_phase56_six_sixteen_four_sixths
#print axioms caps_phase56_six_sixteen_high_profile
#print axioms caps_phase56_six_sixteen_high_values
end W20ScalarT240.Terminal56SixSixteenLowFutureClosed
