import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenOneNineNineFuture25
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

theorem one_nine_nine_future25_forced_carries
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    carry q (L - 25) = 1 ∧ carry q (L - 26) = 1 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have ql21 : carry q 21 = 1 := by
    have hb := row_bit q L 20 hq (by omega)
    rw [row_low q 20, h20]
    omega
  have ql22 : carry q 22 = 1 := by rw [row_low q 21, h21, ql21]
  have ql23 : carry q 23 = 1 := by rw [row_low q 22, h22, ql22]
  have ql24 : carry q 24 = 0 := by rw [row_low q 23, h23, ql23]
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have qh25bit := row_bit q L (L - 25) hq (Nat.sub_le L 25)
  have qh26bit := row_bit q L (L - 26) hq (Nat.sub_le L 26)
  have qh25one : carry q (L - 25) = 1 := by
    by_cases hone : carry q (L - 25) = 1
    · exact hone
    · have qh25zero : carry q (L - 25) = 0 := by omega
      have qh24 : carry q (L - 24) = 0 := by
        have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
          row_high q L 24 hq (by omega)
        rw [h24, qh25zero] at he
        exact he
      have qh23 : carry q (L - 23) = 0 := by
        have he : carry q (L - 23) = (q 23 + carry q (L - 24)) / 10 :=
          row_high q L 23 hq (by omega)
        rw [h23, qh24] at he
        exact he
      have qh22 : carry q (L - 22) = 1 := by
        have he : carry q (L - 22) = (q 22 + carry q (L - 23)) / 10 :=
          row_high q L 22 hq (by omega)
        rw [h22, qh23] at he
        exact he
      have qh21 : carry q (L - 21) = 1 := by
        have he : carry q (L - 21) = (q 21 + carry q (L - 22)) / 10 :=
          row_high q L 21 hq (by omega)
        rw [h21, qh22] at he
        exact he
      have b21 : B 21 = 4 := by
        have he := row_grow q L 20 hq (by omega) hg
        simpa only [ql21, h21, h20, qh21] using he
      have b22 : B 22 = 9 := by
        have he := row_grow q L 21 hq (by omega) hg
        simpa only [ql22, h22, h21, qh22] using he
      have b23 : B 23 = 9 := by
        have he := row_grow q L 22 hq (by omega) hg
        simpa only [ql23, h23, h22, qh23] using he
      have b24 : B 24 = 10 := by
        have he := row_grow q L 23 hq (by omega) hg
        simpa only [ql24, h24, h23, qh24] using he
      have b25 : B 25 = 18 := by
        have he := row_grow q L 24 hq (by omega) hg
        simpa only [ql25, h25, h24, qh25zero] using he
      have bl22 : carry B 22 = 0 := by
        have hb := row_bit B (L + 1) 21 hB (by omega)
        rw [row_low B 21, b21]
        omega
      have bl23 : carry B 23 = 0 := by rw [row_low B 22, b22, bl22]
      have bl24 : carry B 24 = 0 := by rw [row_low B 23, b23, bl23]
      have bl25 : carry B 25 = 1 := by rw [row_low B 24, b24, bl24]
      have bh26bit := row_bit B (L + 1) ((L + 1) - 26) hB (Nat.sub_le (L + 1) 26)
      have ch26bit := row_bit C (L + 1) ((L + 1) - 26) hC (Nat.sub_le (L + 1) 26)
      have bh25 : carry B ((L + 1) - 25) = 1 := by
        have he : carry B ((L + 1) - 25) =
            (B 25 + carry B ((L + 1) - 26)) / 10 := row_high B (L + 1) 25 hB (by omega)
        rw [b25] at he
        omega
      have c24 : C 24 = 1 := by
        have he := row_ng B (L + 1) 24 hB (by omega) hB0
        simpa only [b24, bl24, bh25] using he
      have cl25 : carry C 25 = 0 := by
        have hb := row_bit C (L + 1) 24 hC (by omega)
        rw [row_low C 24, c24]
        omega
      have c25 : C 25 = 17 + carry B ((L + 1) - 26) := by
        have he : C 25 = (B 25 + carry B 25) % 10 +
            (B 25 + carry B ((L + 1) - 26)) % 10 := row_ng B (L + 1) 25 hB (by omega) hB0
        rw [b25, bl25] at he
        omega
      have small25 : C 25 % 10 + (C 25 + carry C ((L + 1) - 26)) % 10 ≤ 9 := by
        have he : nextColumns C (L + 1) 25 = (C 25 + carry C 25) % 10 +
            (C 25 + carry C ((L + 1) - 26)) % 10 := row_ng C (L + 1) 25 hC (by omega) hC0
        simp only [cl25, Nat.add_zero] at he
        rw [← he]
        exact hsmall 25 (by omega)
      have bhCases : carry B ((L + 1) - 26) = 0 ∨ carry B ((L + 1) - 26) = 1 := by omega
      have chCases : carry C ((L + 1) - 26) = 0 ∨ carry C ((L + 1) - 26) = 1 := by omega
      rcases bhCases with hb | hb <;> rcases chCases with hc | hc <;>
        rw [c25, hb, hc] at small25 <;> omega
  have qh26one : carry q (L - 26) = 1 := by
    have he : carry q (L - 25) = (q 25 + carry q (L - 26)) / 10 :=
      row_high q L 25 hq (by omega)
    rw [qh25one, h25] at he
    omega
  exact ⟨qh25one, qh26one⟩

#print axioms one_nine_nine_future25_forced_carries
end P196.Research.SeventeenOneNineNineFuture25
