import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check80:Gate 80 ∧ GoodPrefix 80:=by decide +kernel
theorem check81:Gate 81 ∧ GoodPrefix 81:=by decide +kernel
theorem check82:Gate 82 ∧ GoodPrefix 82:=by decide +kernel
theorem check83:Gate 83 ∧ GoodPrefix 83:=by decide +kernel
theorem check84:Gate 84 ∧ GoodPrefix 84:=by decide +kernel
theorem check85:Gate 85 ∧ GoodPrefix 85:=by decide +kernel
theorem check86:Gate 86 ∧ GoodPrefix 86:=by decide +kernel
theorem check87:Gate 87 ∧ GoodPrefix 87:=by decide +kernel
theorem check88:Gate 88 ∧ GoodPrefix 88:=by decide +kernel
theorem check89:Gate 89 ∧ GoodPrefix 89:=by decide +kernel
theorem check90:Gate 90 ∧ GoodPrefix 90:=by decide +kernel
theorem check91:Gate 91 ∧ GoodPrefix 91:=by decide +kernel
theorem check92:Gate 92 ∧ GoodPrefix 92:=by decide +kernel
theorem check93:Gate 93 ∧ GoodPrefix 93:=by decide +kernel
theorem check94:Gate 94 ∧ GoodPrefix 94:=by decide +kernel
theorem check95:Gate 95 ∧ GoodPrefix 95:=by decide +kernel
theorem check96:Gate 96 ∧ GoodPrefix 96:=by decide +kernel
theorem check97:Gate 97 ∧ GoodPrefix 97:=by decide +kernel
theorem check98:Gate 98 ∧ GoodPrefix 98:=by decide +kernel
theorem check99:Gate 99 ∧ GoodPrefix 99:=by decide +kernel
theorem gateBlock4 (t:Nat)(ha:80≤t)(hb:t<100):Gate t ∧ GoodPrefix t:=by
  by_cases h80:t=80
  · rw [h80];exact check80
  by_cases h81:t=81
  · rw [h81];exact check81
  by_cases h82:t=82
  · rw [h82];exact check82
  by_cases h83:t=83
  · rw [h83];exact check83
  by_cases h84:t=84
  · rw [h84];exact check84
  by_cases h85:t=85
  · rw [h85];exact check85
  by_cases h86:t=86
  · rw [h86];exact check86
  by_cases h87:t=87
  · rw [h87];exact check87
  by_cases h88:t=88
  · rw [h88];exact check88
  by_cases h89:t=89
  · rw [h89];exact check89
  by_cases h90:t=90
  · rw [h90];exact check90
  by_cases h91:t=91
  · rw [h91];exact check91
  by_cases h92:t=92
  · rw [h92];exact check92
  by_cases h93:t=93
  · rw [h93];exact check93
  by_cases h94:t=94
  · rw [h94];exact check94
  by_cases h95:t=95
  · rw [h95];exact check95
  by_cases h96:t=96
  · rw [h96];exact check96
  by_cases h97:t=97
  · rw [h97];exact check97
  by_cases h98:t=98
  · rw [h98];exact check98
  by_cases h99:t=99
  · rw [h99];exact check99
  omega
#print axioms gateBlock4
end Fusion196.StandaloneCenteredRecharge
