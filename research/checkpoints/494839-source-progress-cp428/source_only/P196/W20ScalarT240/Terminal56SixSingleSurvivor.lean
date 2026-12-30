import P196.W20ScalarT240.Terminal56SixTwoSurvivors
import P196.W20ScalarT240.Terminal56SixSixteenTwelveClosedActual

namespace W20ScalarT240.Terminal56SixSingleSurvivor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixTwoSurvivors.ActualProfile width rows base
  sixth56 : (rows.getD (base+56) []).getD 5 0=16

/-- The complete accepted two-survivor history is retained. The pending local12
closure removes that alternative under the original phase56 three-entry caller;
the fifth16 premise is obtained from the same original history. -/
theorem caps_phase56_six_single_survivor_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ActualProfile width rows base := by
  have p := Terminal56SixTwoSurvivors.caps_phase56_six_two_survivor_profile
    width rows hc base hb h56
  have no12 : (rows.getD (base+56) []).getD 5 0≠12 :=
    fun h => Terminal56SixSixteenTwelveClosed.caps_phase56_six_sixteen_twelve_excluded
      width rows hc base hb h56 p.prior.fifth56 h
  refine ⟨p,?_⟩
  have h := p.sixth56
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  exact h.resolve_left no12

theorem caps_phase56_six_fifth_and_sixth_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0=16 ∧
      (rows.getD (base+56) []).getD 5 0=16 := by
  have p := caps_phase56_six_single_survivor_profile width rows hc base hb h56
  exact ⟨p.prior.prior.fifth56,p.sixth56⟩

#print axioms caps_phase56_six_single_survivor_profile
#print axioms caps_phase56_six_fifth_and_sixth_sixteen
end W20ScalarT240.Terminal56SixSingleSurvivor
