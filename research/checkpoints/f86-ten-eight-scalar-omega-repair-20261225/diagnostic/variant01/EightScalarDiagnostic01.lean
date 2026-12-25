import Std

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

namespace EightScalarDiagnostic01

def EightNextCases (x k : Nat) : Prop :=
  (x = 4 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 6 ∧ k = 9) ∨
  (x = 7 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 8 ∧ k = 10) ∨
  (x = 9 ∧ (k = 10 ∨ k = 14)) ∨
  ((x = 10 ∨ x = 11) ∧ k = 11)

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
  simp only [EightNextCases]
  omega

#print axioms eight_next_scalar
end EightScalarDiagnostic01
