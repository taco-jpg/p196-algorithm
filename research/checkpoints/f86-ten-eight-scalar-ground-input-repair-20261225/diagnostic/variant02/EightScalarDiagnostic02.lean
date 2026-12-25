import Std

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

namespace EightScalarDiagnostic02

def EightNextCases (x k : Nat) : Prop :=
  (x = 4 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 6 ∧ k = 9) ∨
  (x = 7 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 8 ∧ k = 10) ∨
  (x = 9 ∧ (k = 10 ∨ k = 14)) ∨
  ((x = 10 ∨ x = 11) ∧ k = 11)

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: bit_cases:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: bit_cases:end"

private theorem two_to_eleven_cases (x : Nat) (hlo : 2 ≤ x) (hhi : x ≤ 11) :
    x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
      x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: two_to_eleven_cases:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: two_to_eleven_cases:end"

theorem eight_next_scalar (x u v w z a b c d y r q k : Nat)
    (hxlo : 2 ≤ x) (hxhi : x ≤ 11)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hz : z ≤ 1)
    (ha : a = (x + u) / 10)
    (hy : y = x % 10 + (x + u) % 10)
    (hb : b = (y + v) / 10)
    (hr : r = y % 10 + (y + v) % 10)
    (hc : c = (r + w) / 10)
    (hq : q = (r + 1) % 10 + (r + w) % 10)
    (hd : d = (q + z) / 10)
    (hk : k = 7 + 4 * a + 2 * b + c)
    (hcut : 1 = (k + d) / 10)
    (hallowed : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14) :
    EightNextCases x k := by
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:start"
  have hxCases := two_to_eleven_cases x hxlo hxhi
  have huCases := bit_cases u hu
  have hvCases := bit_cases v hv
  have hwCases := bit_cases w hw
  have hzCases := bit_cases z hz
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:before_ten_case_split"
  rcases hxCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:before_ground_leaf_simp" <;>
    simp_all [EightNextCases]
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:end"

#print axioms eight_next_scalar
end EightScalarDiagnostic02
