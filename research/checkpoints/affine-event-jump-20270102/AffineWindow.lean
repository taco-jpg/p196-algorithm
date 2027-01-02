import Lean

namespace P196AffineEventJump

-- Source-only draft. No kernel check was available in this run.
-- Arithmetic lemma for preserving a branch inequality across an affine lap
-- window; this does not yet formalize the decimal RLE simulation.
theorem nonnegative_on_window
    (a b c M u j : Int)
    (hu : 0 ≤ u) (hj : 0 ≤ j) (hjM : j ≤ M + u)
    (hpos : 0 ≤ c → 0 ≤ a ∧ 0 ≤ b)
    (hneg : c ≤ 0 → 0 ≤ a + c * M ∧ 0 ≤ b + c) :
    0 ≤ a + b * u + c * j := by
  by_cases hc : 0 ≤ c
  · obtain ⟨ha, hb⟩ := hpos hc
    have hbu : 0 ≤ b * u := Int.mul_nonneg hb hu
    have hcj : 0 ≤ c * j := Int.mul_nonneg hc hj
    omega
  · have hc' : c ≤ 0 := by omega
    obtain ⟨ha, hb⟩ := hneg hc'
    have hbu : 0 ≤ (b + c) * u := Int.mul_nonneg hb hu
    have hg : 0 ≤ M + u - j := by omega
    have hn : 0 ≤ -c := by omega
    have hcg : 0 ≤ (-c) * (M + u - j) := Int.mul_nonneg hn hg
    have hid :
        a + b * u + c * j =
          (a + c * M) + (b + c) * u + (-c) * (M + u - j) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.neg_mul]
      omega
    rw [hid]
    omega

end P196AffineEventJump
