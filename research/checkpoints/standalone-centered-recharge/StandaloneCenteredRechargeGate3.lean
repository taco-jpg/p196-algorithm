import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check60:Gate 60 ∧ GoodPrefix 60:=by decide +kernel
theorem check61:Gate 61 ∧ GoodPrefix 61:=by decide +kernel
theorem check62:Gate 62 ∧ GoodPrefix 62:=by decide +kernel
theorem check63:Gate 63 ∧ GoodPrefix 63:=by decide +kernel
theorem check64:Gate 64 ∧ GoodPrefix 64:=by decide +kernel
theorem check65:Gate 65 ∧ GoodPrefix 65:=by decide +kernel
theorem check66:Gate 66 ∧ GoodPrefix 66:=by decide +kernel
theorem check67:Gate 67 ∧ GoodPrefix 67:=by decide +kernel
theorem check68:Gate 68 ∧ GoodPrefix 68:=by decide +kernel
theorem check69:Gate 69 ∧ GoodPrefix 69:=by decide +kernel
theorem check70:Gate 70 ∧ GoodPrefix 70:=by decide +kernel
theorem check71:Gate 71 ∧ GoodPrefix 71:=by decide +kernel
theorem check72:Gate 72 ∧ GoodPrefix 72:=by decide +kernel
theorem check73:Gate 73 ∧ GoodPrefix 73:=by decide +kernel
theorem check74:Gate 74 ∧ GoodPrefix 74:=by decide +kernel
theorem check75:Gate 75 ∧ GoodPrefix 75:=by decide +kernel
theorem check76:Gate 76 ∧ GoodPrefix 76:=by decide +kernel
theorem check77:Gate 77 ∧ GoodPrefix 77:=by decide +kernel
theorem check78:Gate 78 ∧ GoodPrefix 78:=by decide +kernel
theorem check79:Gate 79 ∧ GoodPrefix 79:=by decide +kernel
theorem gateBlock3 (t:Nat)(ha:60≤t)(hb:t<80):Gate t ∧ GoodPrefix t:=by
  by_cases h60:t=60
  · rw [h60];exact check60
  by_cases h61:t=61
  · rw [h61];exact check61
  by_cases h62:t=62
  · rw [h62];exact check62
  by_cases h63:t=63
  · rw [h63];exact check63
  by_cases h64:t=64
  · rw [h64];exact check64
  by_cases h65:t=65
  · rw [h65];exact check65
  by_cases h66:t=66
  · rw [h66];exact check66
  by_cases h67:t=67
  · rw [h67];exact check67
  by_cases h68:t=68
  · rw [h68];exact check68
  by_cases h69:t=69
  · rw [h69];exact check69
  by_cases h70:t=70
  · rw [h70];exact check70
  by_cases h71:t=71
  · rw [h71];exact check71
  by_cases h72:t=72
  · rw [h72];exact check72
  by_cases h73:t=73
  · rw [h73];exact check73
  by_cases h74:t=74
  · rw [h74];exact check74
  by_cases h75:t=75
  · rw [h75];exact check75
  by_cases h76:t=76
  · rw [h76];exact check76
  by_cases h77:t=77
  · rw [h77];exact check77
  by_cases h78:t=78
  · rw [h78];exact check78
  by_cases h79:t=79
  · rw [h79];exact check79
  omega
#print axioms gateBlock3
end Fusion196.StandaloneCenteredRecharge
