import P196.W20ScalarT240.Terminal56SixRemainingFiveSevenActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveClosedActual

namespace W20ScalarT240.Terminal56SixRemainingSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase56_six_sixteen_sixteen_remaining_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+55) []).getD 6 0=7 := by
  have values := Terminal56SixRemainingFiveSeven.caps_phase56_six_sixteen_sixteen_remaining_five_seven
    width rows hc base hb h56 h16 hSixteen
  have no5 : (rows.getD (base+55) []).getD 6 0≠5 :=
    fun h => Terminal56SixSixteenSixteenFiveClosed.caps_phase56_six_sixteen_sixteen_five_excluded
      width rows hc base hb h56 h16 hSixteen h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  exact values.resolve_left no5

/-- The entire previous five/seven profile is retained, including Remaining
and its complete SingleSurvivor history. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixRemainingFiveSeven.OriginalProfile width rows base
  seventh55 : (rows.getD (base+55) []).getD 6 0=7

theorem caps_phase56_six_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixRemainingFiveSeven.caps_phase56_six_five_seven_profile
    width rows hc base hb h56
  have single := prior.prior.prior
  exact ⟨prior,caps_phase56_six_sixteen_sixteen_remaining_seven
    width rows hc base hb h56 single.prior.prior.fifth56 single.sixth56⟩

theorem caps_phase56_six_remaining_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+55) []).getD 6 0=7 :=
  (caps_phase56_six_seven_profile width rows hc base hb h56).seventh55

#print axioms caps_phase56_six_sixteen_sixteen_remaining_seven
#print axioms caps_phase56_six_seven_profile
#print axioms caps_phase56_six_remaining_seven
end W20ScalarT240.Terminal56SixRemainingSeven
