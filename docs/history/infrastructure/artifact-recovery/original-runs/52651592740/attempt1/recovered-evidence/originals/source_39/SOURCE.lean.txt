import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenNineClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoSixth.OriginalProfile width rows base
  future : Terminal65ThirteenEightTenNineClosed.RefinedProfile rows base
  fifth65 : (rows.getD (base+65) []).getD 4 0∈[6,7,8]

theorem caps_phase56_six_sixteen_sixteen_two_nine_closed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoSixth.caps_phase56_six_sixteen_sixteen_two_sixth_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,x,a,b,c,d,k,u,D,p⟩ := prior.future.prior.future
  have future :=
    Terminal65ThirteenEightTenNineClosed.caps_phase65_thirteen_eight_ten_no_nine_profile
      width rows hc base hb p.q65four
  have oldValues := prior.future.fifth65
  have newValues := future.fifth_values
  have values : (rows.getD (base+65) []).getD 4 0∈[6,7,8] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at oldValues newValues ⊢
    omega
  exact { prior := prior, future := future, fifth65 := values }

theorem caps_phase56_six_sixteen_sixteen_two_nine_closed_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    (rows.getD (base+65) []).getD 4 0∈[6,7,8] :=
  (caps_phase56_six_sixteen_sixteen_two_nine_closed_profile
    width rows hc base hb h56 h16 hSixteen hTwo).fifth65

#print axioms caps_phase56_six_sixteen_sixteen_two_nine_closed_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_nine_closed_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoNineClosed
