import P196.W20ScalarT240.Terminal56SixRemainingSeventhActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenThreeCorrectedClosed
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSixClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightCorrectedClosed

namespace W20ScalarT240.Terminal56SixRemainingFiveSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase56_six_sixteen_sixteen_remaining_five_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16) :
    (rows.getD (base+55) []).getD 6 0∈[5,7] := by
  have values := Terminal56SixRemainingSeventh.caps_phase56_six_sixteen_sixteen_remaining_seventh
    width rows hc base hb h56 h16 hSixteen
  have no3 : (rows.getD (base+55) []).getD 6 0≠3 :=
    fun h => Terminal56SixSixteenSixteenThreeCorrectedClosed.caps_phase56_six_sixteen_sixteen_three_corrected_excluded
      width rows hc base hb h56 h16 hSixteen h
  have no6 : (rows.getD (base+55) []).getD 6 0≠6 :=
    fun h => Terminal56SixSixteenSixteenSixClosed.caps_phase56_six_sixteen_sixteen_six_excluded
      width rows hc base hb h56 h16 hSixteen h
  have no8 : (rows.getD (base+55) []).getD 6 0≠8 :=
    fun h => Terminal56SixSixteenSixteenEightCorrectedClosed.caps_phase56_six_sixteen_sixteen_eight_corrected_excluded
      width rows hc base hb h56 h16 hSixteen h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
  omega

/-- The entire previous Remaining profile is retained, including its
complete SingleSurvivor prior. Only the residual seventh55 cover changes. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixRemainingSeventh.OriginalProfile width rows base
  remaining55 : (rows.getD (base+55) []).getD 6 0∈[5,7]

theorem caps_phase56_six_five_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    OriginalProfile width rows base := by
  have prior := Terminal56SixRemainingSeventh.caps_phase56_six_remaining_profile
    width rows hc base hb h56
  have single := prior.prior
  exact ⟨prior,caps_phase56_six_sixteen_sixteen_remaining_five_seven
    width rows hc base hb h56 single.prior.prior.fifth56 single.sixth56⟩

theorem caps_phase56_six_remaining_five_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+55) []).getD 6 0∈[5,7] :=
  (caps_phase56_six_five_seven_profile width rows hc base hb h56).remaining55

#print axioms caps_phase56_six_sixteen_sixteen_remaining_five_seven
#print axioms caps_phase56_six_five_seven_profile
#print axioms caps_phase56_six_remaining_five_seven
end W20ScalarT240.Terminal56SixRemainingFiveSeven
