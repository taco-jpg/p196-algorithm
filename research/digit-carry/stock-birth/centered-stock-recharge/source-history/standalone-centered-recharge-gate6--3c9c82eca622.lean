import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check120:Gate 120 ∧ GoodPrefix 120:=by decide +kernel
theorem check121:Gate 121 ∧ GoodPrefix 121:=by decide +kernel
theorem check122:Gate 122 ∧ GoodPrefix 122:=by decide +kernel
theorem check123:Gate 123 ∧ GoodPrefix 123:=by decide +kernel
theorem check124:Gate 124 ∧ GoodPrefix 124:=by decide +kernel
theorem check125:Gate 125 ∧ GoodPrefix 125:=by decide +kernel
theorem check126:Gate 126 ∧ GoodPrefix 126:=by decide +kernel
theorem check127:Gate 127 ∧ GoodPrefix 127:=by decide +kernel
theorem check128:Gate 128 ∧ GoodPrefix 128:=by decide +kernel
theorem check129:Gate 129 ∧ GoodPrefix 129:=by decide +kernel
theorem check130:Gate 130 ∧ GoodPrefix 130:=by decide +kernel
theorem check131:Gate 131 ∧ GoodPrefix 131:=by decide +kernel
theorem check132:Gate 132 ∧ GoodPrefix 132:=by decide +kernel
theorem check133:Gate 133 ∧ GoodPrefix 133:=by decide +kernel
theorem check134:Gate 134 ∧ GoodPrefix 134:=by decide +kernel
theorem check135:Gate 135 ∧ GoodPrefix 135:=by decide +kernel
theorem check136:Gate 136 ∧ GoodPrefix 136:=by decide +kernel
theorem check137:Gate 137 ∧ GoodPrefix 137:=by decide +kernel
theorem check138:Gate 138 ∧ GoodPrefix 138:=by decide +kernel
theorem gateBlock6 (t:Nat)(ha:120≤t)(hb:t<139):Gate t ∧ GoodPrefix t:=by
  by_cases h120:t=120
  · rw [h120];exact check120
  by_cases h121:t=121
  · rw [h121];exact check121
  by_cases h122:t=122
  · rw [h122];exact check122
  by_cases h123:t=123
  · rw [h123];exact check123
  by_cases h124:t=124
  · rw [h124];exact check124
  by_cases h125:t=125
  · rw [h125];exact check125
  by_cases h126:t=126
  · rw [h126];exact check126
  by_cases h127:t=127
  · rw [h127];exact check127
  by_cases h128:t=128
  · rw [h128];exact check128
  by_cases h129:t=129
  · rw [h129];exact check129
  by_cases h130:t=130
  · rw [h130];exact check130
  by_cases h131:t=131
  · rw [h131];exact check131
  by_cases h132:t=132
  · rw [h132];exact check132
  by_cases h133:t=133
  · rw [h133];exact check133
  by_cases h134:t=134
  · rw [h134];exact check134
  by_cases h135:t=135
  · rw [h135];exact check135
  by_cases h136:t=136
  · rw [h136];exact check136
  by_cases h137:t=137
  · rw [h137];exact check137
  by_cases h138:t=138
  · rw [h138];exact check138
  omega
#print axioms gateBlock6
end Fusion196.StandaloneCenteredRecharge
