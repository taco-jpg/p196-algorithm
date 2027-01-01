import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check100:Gate 100 ∧ GoodPrefix 100:=by decide +kernel
theorem check101:Gate 101 ∧ GoodPrefix 101:=by decide +kernel
theorem check102:Gate 102 ∧ GoodPrefix 102:=by decide +kernel
theorem check103:Gate 103 ∧ GoodPrefix 103:=by decide +kernel
theorem check104:Gate 104 ∧ GoodPrefix 104:=by decide +kernel
theorem check105:Gate 105 ∧ GoodPrefix 105:=by decide +kernel
theorem check106:Gate 106 ∧ GoodPrefix 106:=by decide +kernel
theorem check107:Gate 107 ∧ GoodPrefix 107:=by decide +kernel
theorem check108:Gate 108 ∧ GoodPrefix 108:=by decide +kernel
theorem check109:Gate 109 ∧ GoodPrefix 109:=by decide +kernel
theorem check110:Gate 110 ∧ GoodPrefix 110:=by decide +kernel
theorem check111:Gate 111 ∧ GoodPrefix 111:=by decide +kernel
theorem check112:Gate 112 ∧ GoodPrefix 112:=by decide +kernel
theorem check113:Gate 113 ∧ GoodPrefix 113:=by decide +kernel
theorem check114:Gate 114 ∧ GoodPrefix 114:=by decide +kernel
theorem check115:Gate 115 ∧ GoodPrefix 115:=by decide +kernel
theorem check116:Gate 116 ∧ GoodPrefix 116:=by decide +kernel
theorem check117:Gate 117 ∧ GoodPrefix 117:=by decide +kernel
theorem check118:Gate 118 ∧ GoodPrefix 118:=by decide +kernel
theorem check119:Gate 119 ∧ GoodPrefix 119:=by decide +kernel
theorem gateBlock5 (t:Nat)(ha:100≤t)(hb:t<120):Gate t ∧ GoodPrefix t:=by
  by_cases h100:t=100
  · rw [h100];exact check100
  by_cases h101:t=101
  · rw [h101];exact check101
  by_cases h102:t=102
  · rw [h102];exact check102
  by_cases h103:t=103
  · rw [h103];exact check103
  by_cases h104:t=104
  · rw [h104];exact check104
  by_cases h105:t=105
  · rw [h105];exact check105
  by_cases h106:t=106
  · rw [h106];exact check106
  by_cases h107:t=107
  · rw [h107];exact check107
  by_cases h108:t=108
  · rw [h108];exact check108
  by_cases h109:t=109
  · rw [h109];exact check109
  by_cases h110:t=110
  · rw [h110];exact check110
  by_cases h111:t=111
  · rw [h111];exact check111
  by_cases h112:t=112
  · rw [h112];exact check112
  by_cases h113:t=113
  · rw [h113];exact check113
  by_cases h114:t=114
  · rw [h114];exact check114
  by_cases h115:t=115
  · rw [h115];exact check115
  by_cases h116:t=116
  · rw [h116];exact check116
  by_cases h117:t=117
  · rw [h117];exact check117
  by_cases h118:t=118
  · rw [h118];exact check118
  by_cases h119:t=119
  · rw [h119];exact check119
  omega
#print axioms gateBlock5
end Fusion196.StandaloneCenteredRecharge
