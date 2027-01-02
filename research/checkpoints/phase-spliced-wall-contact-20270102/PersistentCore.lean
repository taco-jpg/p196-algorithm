import Lean

namespace P196PhaseSplice

-- Source-only, not kernel-checked. Arithmetic part of a persistent-core lemma.
-- The indexing and correspondence to the original reverse-add remain to formalize.
theorem carry_zero_run (c : Nat) (hc : c ≤ 1) :
    (0+c)/10 = 0 ∧ (0 + ((0+c)/10)) % 10 = 0 := by
  omega

theorem carry_eighteen_run (c : Nat) (hc : c ≤ 1) :
    (18+c)/10 = 1 ∧ (18 + ((18+c)/10)) % 10 = 9 := by
  omega

theorem carry_nine_run (c : Nat) (hc : c ≤ 1) :
    (9+c)/10 = c ∧ ((9+c)%10 = 9 ∨ (9+c)%10 = 0) := by
  omega

-- Nondepleting arithmetic branches: if the intercept and drift are
-- nonnegative then the inequality is valid at every natural lap.
theorem affine_branch_forever (a b : Int) (j : Nat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a + b * (j : Int) :=
  Int.add_nonneg ha (Int.mul_nonneg hb (Int.ofNat_nonneg j))

end P196PhaseSplice
