import Std

/- Arithmetic layer only. Uncompiled, not an original-step theorem.
   Intended for Lean 4.19.0. -/
namespace P196.StockEpochRankBudget

theorem nine_column (q ci co : Nat)
    (hq : q ≤ 18) (hi : ci ≤ 1) (ho : co ≤ 1)
    (h : q + ci = 9 + 10 * co) :
    (q = 18 ∧ ci = 1 ∧ co = 1) ∨
    (q = 8 ∧ ci = 1 ∧ co = 0) ∨
    (q = 9 ∧ ci = 0 ∧ co = 0) := by omega

theorem nine_carry_nonincrease (q ci co : Nat)
    (hq : q ≤ 18) (hi : ci ≤ 1) (ho : co ≤ 1)
    (h : q + ci = 9 + 10 * co) : co ≤ ci := by omega

theorem stock_budget (w k W K g : Nat)
    (hk : 0 < k) (hg : g ≤ 1) (hw : W = w + g)
    (hf : g = 0 → (K = k ∨ K = k - 2))
    (hG : g = 1 → K = k - 1) : W + K ≤ w + k := by
  by_cases h : g = 0
  · rcases hf h with hK | hK <;> omega
  · have h1 : g = 1 := by omega
    have hK := hG h1
    omega

theorem alias_upper (w k W K e g : Nat)
    (hk : 0 < k) (he : 2 * e = w + k)
    (hg : g ≤ 1) (hw : W = w + g)
    (hf : g = 0 → (K = k ∨ K = k - 2))
    (hG : g = 1 → K = k - 1) : 2 * e ≤ W + K + 2 := by
  by_cases h : g = 0
  · rcases hf h with hK | hK <;> omega
  · have h1 : g = 1 := by omega
    have hK := hG h1
    omega

theorem alias_two_candidates (w k W K e g : Nat)
    (hk : 0 < k) (hKpos : 0 < K) (he : 2 * e = w + k)
    (hg : g ≤ 1) (hw : W = w + g)
    (hf : g = 0 → (K = k ∨ K = k - 2))
    (hG : g = 1 → K = k - 1) :
    2 * e = W + K ∨ 2 * e = W + K + 2 := by
  by_cases h : g = 0
  · rcases hf h with hK | hK <;> omega
  · have h1 : g = 1 := by omega
    have hK := hG h1
    omega

theorem singleton_eighteen (a b : Nat)
    (ha : a ≤ 4) (hb : b ≤ 4)
    (h : 10 * a = 18 + b) : a = 2 ∧ b = 2 := by omega

end P196.StockEpochRankBudget
