import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightClosedActual
import P196.W20ScalarT240.Terminal56SixSingleSurvivorActual

namespace W20ScalarT240.Terminal56SixRemainingSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase56_six_sixteen_sixteen_remaining_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+55) []).getD 6 0∈[3,5,6,7] := by
  have prior := Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_future_values
    width rows hc base hb h56 h16 hSixteen
  have no2 : (rows.getD (base+55) []).getD 6 0≠2 :=
    fun h => Terminal56SixSixteenSixteenTwoClosed.caps_phase56_six_sixteen_sixteen_two_excluded
      width rows hc base hb h56 h16 hSixteen h
  have no8 : (rows.getD (base+55) []).getD 6 0≠8 :=
    fun h => Terminal56SixSixteenSixteenEightClosed.caps_phase56_six_sixteen_sixteen_eight_excluded
      width rows hc base hb h56 h16 hSixteen h
  have values := prior.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSingleSurvivor.ActualProfile width rows base
  remaining55 : (rows.getD (base+55) []).getD 6 0∈[3,5,6,7]

theorem caps_phase56_six_remaining_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    OriginalProfile width rows base := by
  have p := Terminal56SixSingleSurvivor.caps_phase56_six_single_survivor_profile
    width rows hc base hb h56
  exact ⟨p,caps_phase56_six_sixteen_sixteen_remaining_seventh
    width rows hc base hb h56 p.prior.prior.fifth56 p.sixth56⟩

theorem caps_phase56_six_remaining_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+55) []).getD 6 0∈[3,5,6,7] :=
  (caps_phase56_six_remaining_profile width rows hc base hb h56).remaining55

#print axioms caps_phase56_six_sixteen_sixteen_remaining_seventh
#print axioms caps_phase56_six_remaining_profile
#print axioms caps_phase56_six_remaining_seventh
end W20ScalarT240.Terminal56SixRemainingSeventh
