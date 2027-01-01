import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check40:Gate 40 ∧ GoodPrefix 40:=by decide +kernel
theorem check41:Gate 41 ∧ GoodPrefix 41:=by decide +kernel
theorem check42:Gate 42 ∧ GoodPrefix 42:=by decide +kernel
theorem check43:Gate 43 ∧ GoodPrefix 43:=by decide +kernel
theorem check44:Gate 44 ∧ GoodPrefix 44:=by decide +kernel
theorem check45:Gate 45 ∧ GoodPrefix 45:=by decide +kernel
theorem check46:Gate 46 ∧ GoodPrefix 46:=by decide +kernel
theorem check47:Gate 47 ∧ GoodPrefix 47:=by decide +kernel
theorem check48:Gate 48 ∧ GoodPrefix 48:=by decide +kernel
theorem check49:Gate 49 ∧ GoodPrefix 49:=by decide +kernel
theorem check50:Gate 50 ∧ GoodPrefix 50:=by decide +kernel
theorem check51:Gate 51 ∧ GoodPrefix 51:=by decide +kernel
theorem check52:Gate 52 ∧ GoodPrefix 52:=by decide +kernel
theorem check53:Gate 53 ∧ GoodPrefix 53:=by decide +kernel
theorem check54:Gate 54 ∧ GoodPrefix 54:=by decide +kernel
theorem check55:Gate 55 ∧ GoodPrefix 55:=by decide +kernel
theorem check56:Gate 56 ∧ GoodPrefix 56:=by decide +kernel
theorem check57:Gate 57 ∧ GoodPrefix 57:=by decide +kernel
theorem check58:Gate 58 ∧ GoodPrefix 58:=by decide +kernel
theorem check59:Gate 59 ∧ GoodPrefix 59:=by decide +kernel
theorem gateBlock2 (t:Nat)(ha:40≤t)(hb:t<60):Gate t ∧ GoodPrefix t:=by
  by_cases h40:t=40
  · rw [h40];exact check40
  by_cases h41:t=41
  · rw [h41];exact check41
  by_cases h42:t=42
  · rw [h42];exact check42
  by_cases h43:t=43
  · rw [h43];exact check43
  by_cases h44:t=44
  · rw [h44];exact check44
  by_cases h45:t=45
  · rw [h45];exact check45
  by_cases h46:t=46
  · rw [h46];exact check46
  by_cases h47:t=47
  · rw [h47];exact check47
  by_cases h48:t=48
  · rw [h48];exact check48
  by_cases h49:t=49
  · rw [h49];exact check49
  by_cases h50:t=50
  · rw [h50];exact check50
  by_cases h51:t=51
  · rw [h51];exact check51
  by_cases h52:t=52
  · rw [h52];exact check52
  by_cases h53:t=53
  · rw [h53];exact check53
  by_cases h54:t=54
  · rw [h54];exact check54
  by_cases h55:t=55
  · rw [h55];exact check55
  by_cases h56:t=56
  · rw [h56];exact check56
  by_cases h57:t=57
  · rw [h57];exact check57
  by_cases h58:t=58
  · rw [h58];exact check58
  by_cases h59:t=59
  · rw [h59];exact check59
  omega
#print axioms gateBlock2
end Fusion196.StandaloneCenteredRecharge
