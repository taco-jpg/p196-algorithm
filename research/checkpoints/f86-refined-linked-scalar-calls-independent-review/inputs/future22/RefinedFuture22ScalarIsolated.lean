import P196.Foundations.LychrelDigitSums
namespace P196.Research.RefinedFuture22ScalarIsolated
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem carry_bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  omega

theorem refined_future22_scalar
    (s q ah bh ch b21 b22 c21 c22 : Nat)
    (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (hb21 : b21 = (s + 1) % 10 + (12 + (s + (q + ah) / 10) / 10) % 10)
    (hb22 : b22 = (q + (s + 1) / 10) % 10 + (s + (q + ah) / 10) % 10)
    (hc21 : c21 = (b21 + 1) % 10 + (b21 + (b22 + bh) / 10) % 10)
    (hc22 : c22 = (b22 + (b21 + 1) / 10) % 10 + (b22 + bh) % 10)
    (hd21 : c21 % 10 + (c21 + (c22 + ch) / 10) % 10 ≤ 9)
    (hd22 : (c22 + c21 / 10) % 10 + (c22 + ch) % 10 ≤ 9) :
    (s = 6 → q ≠ 1 ∧ q ≠ 2) ∧ (s = 10 → q ≠ 9) := by
  have hBad : (s = 6 ∧ q = 1) ∨ (s = 6 ∧ q = 2) ∨
      (s = 10 ∧ q = 9) → False := by
    intro h
    have hA : ah = 0 ∨ ah = 1 := carry_bit_cases ah hah
    have hB : bh = 0 ∨ bh = 1 := carry_bit_cases bh hbh
    have hC : ch = 0 ∨ ch = 1 := carry_bit_cases ch hch
    rcases h with ⟨hs, hq⟩ | ⟨hs, hq⟩ | ⟨hs, hq⟩ <;>
      rcases hA with hA | hA <;>
      rcases hB with hB | hB <;>
      rcases hC with hC | hC <;>
      subst s q ah bh ch <;> subst b21 b22 c21 c22 <;> simp at hd21 hd22
  refine ⟨?_, ?_⟩
  · intro hs
    exact ⟨fun hq => hBad (Or.inl ⟨hs, hq⟩),
      fun hq => hBad (Or.inr (Or.inl ⟨hs, hq⟩))⟩
  · intro hs hq
    exact hBad (Or.inr (Or.inr ⟨hs, hq⟩))


#print axioms refined_future22_scalar
end P196.Research.RefinedFuture22ScalarIsolated
