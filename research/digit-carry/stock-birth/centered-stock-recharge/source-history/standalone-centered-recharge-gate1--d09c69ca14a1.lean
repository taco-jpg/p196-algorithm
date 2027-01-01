import StandaloneCenteredRechargeData
namespace Fusion196.StandaloneCenteredRecharge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check20:Gate 20 ∧ GoodPrefix 20:=by decide +kernel
theorem check21:Gate 21 ∧ GoodPrefix 21:=by decide +kernel
theorem check22:Gate 22 ∧ GoodPrefix 22:=by decide +kernel
theorem check23:Gate 23 ∧ GoodPrefix 23:=by decide +kernel
theorem check24:Gate 24 ∧ GoodPrefix 24:=by decide +kernel
theorem check25:Gate 25 ∧ GoodPrefix 25:=by decide +kernel
theorem check26:Gate 26 ∧ GoodPrefix 26:=by decide +kernel
theorem check27:Gate 27 ∧ GoodPrefix 27:=by decide +kernel
theorem check28:Gate 28 ∧ GoodPrefix 28:=by decide +kernel
theorem check29:Gate 29 ∧ GoodPrefix 29:=by decide +kernel
theorem check30:Gate 30 ∧ GoodPrefix 30:=by decide +kernel
theorem check31:Gate 31 ∧ GoodPrefix 31:=by decide +kernel
theorem check32:Gate 32 ∧ GoodPrefix 32:=by decide +kernel
theorem check33:Gate 33 ∧ GoodPrefix 33:=by decide +kernel
theorem check34:Gate 34 ∧ GoodPrefix 34:=by decide +kernel
theorem check35:Gate 35 ∧ GoodPrefix 35:=by decide +kernel
theorem check36:Gate 36 ∧ GoodPrefix 36:=by decide +kernel
theorem check37:Gate 37 ∧ GoodPrefix 37:=by decide +kernel
theorem check38:Gate 38 ∧ GoodPrefix 38:=by decide +kernel
theorem check39:Gate 39 ∧ GoodPrefix 39:=by decide +kernel
theorem gateBlock1 (t:Nat)(ha:20≤t)(hb:t<40):Gate t ∧ GoodPrefix t:=by
  by_cases h20:t=20
  · rw [h20];exact check20
  by_cases h21:t=21
  · rw [h21];exact check21
  by_cases h22:t=22
  · rw [h22];exact check22
  by_cases h23:t=23
  · rw [h23];exact check23
  by_cases h24:t=24
  · rw [h24];exact check24
  by_cases h25:t=25
  · rw [h25];exact check25
  by_cases h26:t=26
  · rw [h26];exact check26
  by_cases h27:t=27
  · rw [h27];exact check27
  by_cases h28:t=28
  · rw [h28];exact check28
  by_cases h29:t=29
  · rw [h29];exact check29
  by_cases h30:t=30
  · rw [h30];exact check30
  by_cases h31:t=31
  · rw [h31];exact check31
  by_cases h32:t=32
  · rw [h32];exact check32
  by_cases h33:t=33
  · rw [h33];exact check33
  by_cases h34:t=34
  · rw [h34];exact check34
  by_cases h35:t=35
  · rw [h35];exact check35
  by_cases h36:t=36
  · rw [h36];exact check36
  by_cases h37:t=37
  · rw [h37];exact check37
  by_cases h38:t=38
  · rw [h38];exact check38
  by_cases h39:t=39
  · rw [h39];exact check39
  omega
#print axioms gateBlock1
end Fusion196.StandaloneCenteredRecharge
