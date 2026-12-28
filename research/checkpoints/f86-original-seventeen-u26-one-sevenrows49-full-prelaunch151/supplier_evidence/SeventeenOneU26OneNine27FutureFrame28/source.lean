import SeventeenOneU26OneNine27Bounds29
namespace P196.Research.SeventeenOneU26OneNine27FutureFrame28
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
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



theorem future_low28
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 30 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9)
    (h26 : q 26 = 9) (h27 : q 27 = 16) :
    carry q 28 = 1 ∧ carry (nextColumns q L) 28 = 0 ∧
      carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1 := by
  obtain ⟨qh25, qh26⟩ := one_nine_nine_future25_forced_carries q L hq hB
    (by omega) hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have ql24 : carry q 24 = 0 := by
    have hb := row_bit q L 23 hq (by omega)
    rw [row_low q 23, h23]
    omega
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have ql26 : carry q 26 = 0 := by rw [row_low q 25, h25, ql25]
  have ql27 : carry q 27 = 0 := by rw [row_low q 26, h26, ql26]
  have ql28 : carry q 28 = 1 := by rw [row_low q 27, h27, ql27]
  have qh24 : carry q (L - 24) = 1 := by
    have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
      row_high q L 24 hq (by omega)
    rw [h24, qh25] at he
    exact he
  have qh27 : carry q (L - 27) = 1 := by
    have hb := row_bit q L (L - 27) hq (Nat.sub_le L 27)
    have he : carry q (L - 26) = (q 26 + carry q (L - 27)) / 10 :=
      row_high q L 26 hq (by omega)
    rw [h26, qh26] at he
    omega
  have b24 : B 24 = 11 := by
    have he := row_grow q L 23 hq (by omega) hg
    simpa only [ql24, h24, h23, qh24] using he
  have b25 : B 25 = 9 := by
    have he := row_grow q L 24 hq (by omega) hg
    simpa only [ql25, h25, h24, qh25] using he
  have b26 : B 26 = 9 := by
    have he := row_grow q L 25 hq (by omega) hg
    simpa only [ql26, h26, h25, qh26] using he
  have b27 : B 27 = 6 := by
    have he := row_grow q L 26 hq (by omega) hg
    simpa only [ql27, h27, h26, qh27] using he
  have bl24bit := row_bit B (L + 1) 24 hB (by omega)
  have bl25 : carry B 25 = 1 := by rw [row_low B 24, b24]; omega
  have bl26 : carry B 26 = 1 := by rw [row_low B 25, b25, bl25]
  have bl27 : carry B 27 = 1 := by rw [row_low B 26, b26, bl26]
  have bl28 : carry B 28 = 0 := by rw [row_low B 27, b27, bl27]
  have bh28bit := row_bit B (L + 1) ((L + 1) - 28) hB (Nat.sub_le (L + 1) 28)
  have c27 : C 27 = 13 + carry B ((L + 1) - 28) := by
    have he : C 27 = (B 27 + carry B 27) % 10 +
        (B 27 + carry B ((L + 1) - 28)) % 10 := row_ng B (L + 1) 27 hB (by omega) hB0
    rw [b27, bl27] at he
    omega
  have cl27bit := row_bit C (L + 1) 27 hC (by omega)
  have cl28 : carry C 28 = 1 := by
    rw [row_low C 27, c27]
    omega
  exact ⟨ql28, bl28, cl28⟩

#print axioms future_low28
end P196.Research.SeventeenOneU26OneNine27FutureFrame28
