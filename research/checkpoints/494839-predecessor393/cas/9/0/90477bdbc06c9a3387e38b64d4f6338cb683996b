import P196.W20ScalarT240.Terminal56SixSurvivorFuture
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenClosedActual

namespace W20ScalarT240.Terminal56SixTwoSurvivors
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSurvivorFuture.ActualProfile width rows base
  sixth56 : (rows.getD (base+56) []).getD 5 0∈[12,16]

theorem caps_phase56_six_two_survivor_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ActualProfile width rows base := by
  have p := Terminal56SixSurvivorFuture.caps_phase56_six_survivor_profile
    width rows hc base hb h56
  have no17 : (rows.getD (base+56) []).getD 5 0≠17 :=
    fun h => Terminal56SixSixteenSeventeenClosed.caps_phase56_six_sixteen_seventeen_excluded
      width rows hc base hb h56 p.fifth56 h
  refine ⟨p,?_⟩
  have h := p.sixth56
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

theorem caps_phase56_six_two_sixths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+56) []).getD 4 0=16 ∧
      (rows.getD (base+56) []).getD 5 0∈[12,16] := by
  have p := caps_phase56_six_two_survivor_profile width rows hc base hb h56
  exact ⟨p.prior.fifth56,p.sixth56⟩

#print axioms caps_phase56_six_two_survivor_profile
#print axioms caps_phase56_six_two_sixths
end W20ScalarT240.Terminal56SixTwoSurvivors
