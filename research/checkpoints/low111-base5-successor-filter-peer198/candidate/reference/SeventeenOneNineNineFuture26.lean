import SeventeenOneNineNineFuture25

namespace P196.Research.SeventeenOneNineNineFuture26
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineFuture25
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

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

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

theorem nine_nine_next_filter
    (q b c v w z : Nat)
    (hqLo : 9 ≤ q) (hqHi : q ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hv : v = q % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hz : z = (9 + (v + b) / 10) % 10)
    (hPrev : z % 10 + (z + (w + c) / 10) % 10 ≤ 9)
    (hNow : w % 10 + (w + c) % 10 ≤ 9) :
    q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by
  have hqCases : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨
      q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hqCases with hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases <;>
    rcases hbCases with hbCases | hbCases <;>
    rcases hcCases with hcCases | hcCases <;>
    subst q b c v w z <;> omega

theorem one_nine_nine_future26_four_values
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 27 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    q 26 = 9 ∨ q 26 = 14 ∨ q 26 = 15 ∨ q 26 = 16 := by
  obtain ⟨qh25, qh26⟩ := one_nine_nine_future25_forced_carries q L hq hB
    (by omega) hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have ql24 : carry q 24 = 0 := by
    have hb := row_bit q L 23 hq (by omega)
    rw [row_low q 23, h23]
    omega
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have ql26 : carry q 26 = 0 := by rw [row_low q 25, h25, ql25]
  have qh24 : carry q (L - 24) = 1 := by
    have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 := row_high q L 24 hq (by omega)
    rw [h24, qh25] at he
    exact he
  have b24 : B 24 = 11 := by
    have he := row_grow q L 23 hq (by omega) hg
    simpa only [ql24, h24, h23, qh24] using he
  have b25 : B 25 = 9 := by
    have he := row_grow q L 24 hq (by omega) hg
    simpa only [ql25, h25, h24, qh25] using he
  have b26 : B 26 = q 26 % 10 := by
    have he := row_grow q L 25 hq (by omega) hg
    simpa only [ql26, Nat.add_zero, h25, qh26] using he
  have bl24bit := row_bit B (L + 1) 24 hB (by omega)
  have bh25bit := row_bit B (L + 1) ((L + 1) - 25) hB (Nat.sub_le (L + 1) 25)
  have bh27bit := row_bit B (L + 1) ((L + 1) - 27) hB (Nat.sub_le (L + 1) 27)
  have ch27bit := row_bit C (L + 1) ((L + 1) - 27) hC (Nat.sub_le (L + 1) 27)
  have bl25 : carry B 25 = 1 := by
    rw [row_low B 24, b24]
    omega
  have bl26 : carry B 26 = 1 := by rw [row_low B 25, b25, bl25]
  have c24 : C 24 ≤ 4 := by
    have he : C 24 = (B 24 + carry B 24) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := row_ng B (L + 1) 24 hB (by omega) hB0
    rw [b24] at he
    omega
  have cl25 : carry C 25 = 0 := by
    have hb := row_bit C (L + 1) 24 hC (by omega)
    rw [row_low C 24]
    omega
  have c25 : C 25 = (9 + carry B ((L + 1) - 26)) % 10 := by
    have he : C 25 = (B 25 + carry B 25) % 10 +
        (B 25 + carry B ((L + 1) - 26)) % 10 := row_ng B (L + 1) 25 hB (by omega) hB0
    rw [b25, bl25] at he
    change C 25 = 0 + (9 + carry B ((L + 1) - 26)) % 10 at he
    simpa only [Nat.zero_add] using he
  have cl26 : carry C 26 = 0 := by
    rw [row_low C 25, cl25, Nat.add_zero, c25]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  have c26 : C 26 = (B 26 + 1) % 10 + (B 26 + carry B ((L + 1) - 27)) % 10 := by
    simpa only [bl26] using row_ng B (L + 1) 26 hB (by omega) hB0
  have bh26 : carry B ((L + 1) - 26) = (B 26 + carry B ((L + 1) - 27)) / 10 :=
    row_high B (L + 1) 26 hB (by omega)
  have ch26 : carry C ((L + 1) - 26) = (C 26 + carry C ((L + 1) - 27)) / 10 :=
    row_high C (L + 1) 26 hC (by omega)
  have z25 : C 25 = (9 + (B 26 + carry B ((L + 1) - 27)) / 10) % 10 := by
    rw [bh26] at c25
    exact c25
  have small25 : C 25 % 10 + (C 25 + (C 26 + carry C ((L + 1) - 27)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 25 hC (by omega) hC0
    simp only [cl25, Nat.add_zero, ch26] at he
    rw [← he]
    exact hsmall 25 (by omega)
  have small26 : C 26 % 10 + (C 26 + carry C ((L + 1) - 27)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 26 hC (by omega) hC0
    simp only [cl26, Nat.add_zero] at he
    rw [← he]
    exact hsmall 26 (by omega)
  have q26lower : 9 ≤ q 26 := by
    have hb := row_bit q L (L - 27) hq (Nat.sub_le L 27)
    have he : carry q (L - 26) = (q 26 + carry q (L - 27)) / 10 := row_high q L 26 hq (by omega)
    rw [qh26] at he
    omega
  exact nine_nine_next_filter (q 26) (carry B ((L + 1) - 27)) (carry C ((L + 1) - 27))
    (B 26) (C 26) (C 25) q26lower (hq.2.2.1 26 (by omega)) bh27bit ch27bit
    b26 c26 z25 small25 small26

#print axioms nine_nine_next_filter
#print axioms one_nine_nine_future26_four_values
end P196.Research.SeventeenOneNineNineFuture26
