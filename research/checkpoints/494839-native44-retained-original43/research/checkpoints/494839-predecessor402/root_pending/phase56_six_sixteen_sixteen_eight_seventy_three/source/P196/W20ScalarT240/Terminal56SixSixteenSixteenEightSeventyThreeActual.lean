import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSixtyNineActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenSixPortsActual
import P196.W20ScalarT240.Terminal69OneZeroSmallActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightSeventyThree
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev take_value := p196OneZeroSmallTakeValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ z : Fin 3, ∃ a b c d : Fin 2,
    Terminal56SixSixteenSixteenEightSixtyNine.ActualProfile width rows base z a b c d
  shared65 : Terminal65ThirteenEightTenSixPorts.RefinedProfile width rows base
  small69 : ∃ w : Fin 9, ∃ a b c d : Fin 2,
    Terminal69OneZeroSmall.ActualProfile rows base w a b c d
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,4]
  cut69_five : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1
  q73 : (rows.getD (base+73) []).take 3=[11,12,15]
  fourth73 : (rows.getD (base+73) []).getD 3 0∈[7,8,16,17]

theorem caps_phase56_six_sixteen_sixteen_eight_seventy_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ActualProfile width rows base := by
  obtain ⟨z,a,b,c,d,prior⟩ :=
    Terminal56SixSixteenSixteenEightSixtyNine.caps_phase56_six_sixteen_sixteen_eight_sixty_nine_profile
      width rows hc base hb h56 h16 hSixteen hEight
  obtain ⟨x,A,B,C,D,E,tight⟩ := prior.prior
  obtain ⟨j,A0,B0,C0,D0,E0,F0,G0,six⟩ := tight.prior
  have shared :=
    Terminal65ThirteenEightTenSixPorts.caps_phase65_thirteen_eight_ten_six_refined_profile
      width rows hc base hb six.q65
  have zero65 : Terminal65ThirteenEightTenSixPorts.H rows base 65 5=0 :=
    tight.cut65_five
  have entry69 : (rows.getD (base+69) []).take 4=[12,10,1,0] := by
    simpa only [zero65,shared.cut67_zero,Nat.mul_zero,Nat.zero_add] using shared.prior.q69
  have zero69 : (rows.getD (base+69) []).getD 3 0=0 :=
    take_value _ _ 4 3 (by decide) entry69
  have small : (rows.getD (base+69) []).getD 4 0≤8 := by
    have selected := prior.selected
    simp only [Terminal56SixSixteenSixteenEightSixtyNine.Pair69,
      List.mem_cons,List.not_mem_nil,or_false] at selected
    omega
  obtain ⟨w,A69,B70,C71,D72,future⟩ :=
    Terminal69OneZeroSmall.caps_phase69_one_zero_small_profile
      width rows hc base hb entry69 small
  exact {
    prior := ⟨z,a,b,c,d,prior⟩
    shared65 := shared
    small69 := ⟨w,A69,B70,C71,D72,future⟩
    q69 := by simpa only [future.fifth69] using future.q69
    cut69_five := future.acut.symm.trans future.cut69_five
    q73 := future.head73
    fourth73 := future.fourth73 }

theorem caps_phase56_six_sixteen_sixteen_eight_seventy_three_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    (rows.getD (base+69) []).take 5=[12,10,1,0,4] ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=1 ∧
    (rows.getD (base+73) []).take 3=[11,12,15] ∧
    (rows.getD (base+73) []).getD 3 0∈[7,8,16,17] := by
  have p := caps_phase56_six_sixteen_sixteen_eight_seventy_three_profile
    width rows hc base hb h56 h16 hSixteen hEight
  exact ⟨p.q69,p.cut69_five,p.q73,p.fourth73⟩

#print axioms caps_phase56_six_sixteen_sixteen_eight_seventy_three_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_seventy_three_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightSeventyThree
