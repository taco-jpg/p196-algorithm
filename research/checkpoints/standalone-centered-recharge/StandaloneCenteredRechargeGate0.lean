import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check0:Gate 0 ∧ GoodPrefix 0:=by decide +kernel
theorem check1:Gate 1 ∧ GoodPrefix 1:=by decide +kernel
theorem check2:Gate 2 ∧ GoodPrefix 2:=by decide +kernel
theorem check3:Gate 3 ∧ GoodPrefix 3:=by decide +kernel
theorem check4:Gate 4 ∧ GoodPrefix 4:=by decide +kernel
theorem check5:Gate 5 ∧ GoodPrefix 5:=by decide +kernel
theorem check6:Gate 6 ∧ GoodPrefix 6:=by decide +kernel
theorem check7:Gate 7 ∧ GoodPrefix 7:=by decide +kernel
theorem check8:Gate 8 ∧ GoodPrefix 8:=by decide +kernel
theorem check9:Gate 9 ∧ GoodPrefix 9:=by decide +kernel
theorem check10:Gate 10 ∧ GoodPrefix 10:=by decide +kernel
theorem check11:Gate 11 ∧ GoodPrefix 11:=by decide +kernel
theorem check12:Gate 12 ∧ GoodPrefix 12:=by decide +kernel
theorem check13:Gate 13 ∧ GoodPrefix 13:=by decide +kernel
theorem check14:Gate 14 ∧ GoodPrefix 14:=by decide +kernel
theorem check15:Gate 15 ∧ GoodPrefix 15:=by decide +kernel
theorem check16:Gate 16 ∧ GoodPrefix 16:=by decide +kernel
theorem check17:Gate 17 ∧ GoodPrefix 17:=by decide +kernel
theorem check18:Gate 18 ∧ GoodPrefix 18:=by decide +kernel
theorem check19:Gate 19 ∧ GoodPrefix 19:=by decide +kernel
theorem gateBlock0 (t:Nat)(ha:0≤t)(hb:t<20):Gate t ∧ GoodPrefix t:=by
  by_cases h0:t=0
  · rw [h0];exact check0
  by_cases h1:t=1
  · rw [h1];exact check1
  by_cases h2:t=2
  · rw [h2];exact check2
  by_cases h3:t=3
  · rw [h3];exact check3
  by_cases h4:t=4
  · rw [h4];exact check4
  by_cases h5:t=5
  · rw [h5];exact check5
  by_cases h6:t=6
  · rw [h6];exact check6
  by_cases h7:t=7
  · rw [h7];exact check7
  by_cases h8:t=8
  · rw [h8];exact check8
  by_cases h9:t=9
  · rw [h9];exact check9
  by_cases h10:t=10
  · rw [h10];exact check10
  by_cases h11:t=11
  · rw [h11];exact check11
  by_cases h12:t=12
  · rw [h12];exact check12
  by_cases h13:t=13
  · rw [h13];exact check13
  by_cases h14:t=14
  · rw [h14];exact check14
  by_cases h15:t=15
  · rw [h15];exact check15
  by_cases h16:t=16
  · rw [h16];exact check16
  by_cases h17:t=17
  · rw [h17];exact check17
  by_cases h18:t=18
  · rw [h18];exact check18
  by_cases h19:t=19
  · rw [h19];exact check19
  omega
#print axioms gateBlock0
end Fusion196.StandaloneCenteredRecharge
