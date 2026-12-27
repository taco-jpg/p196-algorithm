import P196.Foundations.LychrelDigitSums

namespace P196.Research.Fourteen62IncomingRepair
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

theorem incoming_twentyone_bounds
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 23 ≤ W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP20 : P 20 = 4) (hPl21 : carry P 21 = 0)
    (hP21lo : 1 ≤ P 21) :
    4 ≤ U 21 ∧ U 21 ≠ 4 ∧ (U 21 = 5 → U 22 ≤ 11) := by
  have ph21bound := row_bit P W (W - 21) hP (Nat.sub_le W 21)
  have ph22bound := row_bit P W (W - 22) hP (Nat.sub_le W 22)
  have p21bound := hP.2.2.1 21 (by omega)
  have rp21 : carry P (W - 21) = (P 21 + carry P (W - 22)) / 10 :=
    row_high P W 21 hP (by omega)
  have ep21 : U 21 = P 21 % 10 + (4 + carry P (W - 21)) % 10 := by
    have h : nextColumns P W 21 = (P 21 + carry P 21) % 10 +
        (P 20 + carry P (W - 21)) % 10 :=
      row_grow P W 20 hP (by omega) hGrowP
    rw [hPU 21 (by omega), hPl21, hP20, Nat.add_zero] at h
    exact h
  have hLower : 4 ≤ U 21 := by
    have hSmall : 4 + carry P (W - 21) < 10 := by omega
    rw [Nat.mod_eq_of_lt hSmall] at ep21
    omega
  have hNotFour : U 21 ≠ 4 := by
    intro hFour
    rw [hFour] at ep21
    have hzero : carry P (W - 21) = 0 := by omega
    rw [hzero] at rp21 ep21
    omega
  refine ⟨hLower, hNotFour, ?_⟩
  intro hFive
  have hP21 : P 21 = 1 ∨ P 21 = 10 := by
    rw [hFive] at ep21
    by_cases hzero : carry P (W - 21) = 0
    · rw [hzero] at rp21 ep21
      exact Or.inl (by omega)
    · have hone : carry P (W - 21) = 1 := by omega
      rw [hone] at rp21 ep21
      exact Or.inr (by omega)
  have ep22 : U 22 = (P 22 + carry P 22) % 10 +
      (P 21 + carry P (W - 22)) % 10 := by
    have h := row_grow P W 21 hP (by omega) hGrowP
    rw [hPU 22 (by omega)] at h
    exact h
  have hd : (P 22 + carry P 22) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rcases hP21 with h | h <;> rw [h] at ep22 <;> omega

#print axioms incoming_twentyone_bounds
end P196.Research.Fourteen62IncomingRepair
