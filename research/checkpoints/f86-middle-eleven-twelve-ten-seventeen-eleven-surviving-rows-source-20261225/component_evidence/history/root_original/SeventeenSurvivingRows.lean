import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenSurvivingRows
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

theorem future_three_values_impossible
    (q e f g b c : Nat) (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (hq : q = 5 ∨ q = 9 ∨ q = 14)
    (hb : b = (q + 1) % 10 + (17 + (q + e) / 10) % 10)
    (hc : c = b % 10 + (b + f) % 10)
    (hLower : 9 ≤ b) (hSmall : (c + 1) % 10 + (c + g) % 10 ≤ 9) :
    False := by
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  have hG : g = 0 ∨ g = 1 := by omega
  rcases hq with hq | hq | hq <;>
    rcases hE with hE | hE <;> rcases hF with hF | hF <;> rcases hG with hG | hG <;>
    subst q e f g <;> subst b c <;> omega

#print axioms future_three_values_impossible

theorem seventeen_future_three_exclusions
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 25 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h18 : q 18 = 17) (h19 : q 19 = 16)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17) :
    q 23 ≠ 5 ∧ q 23 ≠ 9 ∧ q 23 ≠ 14 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have ql18bit := row_bit q L 18 hq (by omega)
  have ql19 : carry q 19 = 1 := by
    rw [row_low q 18, h18]
    omega
  have ql20 : carry q 20 = 1 := by
    rw [row_low q 19, h19, ql19]
  have qh20bit := row_bit q L (L - 20) hq (Nat.sub_le L 20)
  have qh19 : carry q (L - 19) = 1 := by
    have he : carry q (L - 19) =
        (q 19 + carry q (L - 20)) / 10 :=
      row_high q L 19 hq (by omega)
    rw [h19] at he
    omega
  have b19 : B 19 = 15 := by
    have he : B 19 = (q 19 + carry q 19) % 10 +
        (q 18 + carry q (L - 19)) % 10 :=
      row_grow q L 18 hq (by omega) hg
    rw [h19, ql19, h18, qh19] at he
    exact he
  have bl19bit := row_bit B (L + 1) 19 hB (by omega)
  have bh20bit := row_bit B (L + 1) ((L + 1) - 20) hB
    (Nat.sub_le (L + 1) 20)
  have bl20 : carry B 20 = 1 := by
    rw [row_low B 19, b19]
    omega
  have ec19 : C 19 = 10 + carry B 19 +
      carry B ((L + 1) - 20) := by
    have he : C 19 = (B 19 + carry B 19) % 10 +
        (B 19 + carry B ((L + 1) - 20)) % 10 :=
      row_ng B (L + 1) 19 hB (by omega) hB0
    rw [b19] at he
    omega
  have cl19bit := row_bit C (L + 1) 19 hC (by omega)
  have cl20 : carry C 20 = 1 := by
    rw [row_low C 19, ec19]
    omega
  have qbit : ∀ i, carry q (L - i) ≤ 1 := by
    intro i
    exact row_bit q L (L - i) hq (Nat.sub_le L i)
  have bbit : ∀ i, carry B ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit : ∀ i, carry C ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have qh20 : carry q (L - 20) = 1 := by
    have hr := row_high q L 20 hq (by omega)
    have hb := qbit 21
    rw [h20] at hr
    omega
  have eb20 : B 20 = (q 20 + 1) % 10 + (q 19 + carry q (L - 20)) % 10 := by
    simpa only [ql20] using row_grow q L 19 hq (by omega) hg
  have b20 : B 20 = 10 := by
    rw [h20, h19, qh20] at eb20
    exact eb20
  have ql21 : carry q 21 = 1 := by
    rw [row_low q 20, h20, ql20]
  have bl21 : carry B 21 = 1 := by
    rw [row_low B 20, b20, bl20]
  have c20 : C 20 = 1 + carry B ((L + 1) - 21) := by
    have he : C 20 = (B 20 + 1) % 10 +
        (B 20 + carry B ((L + 1) - 21)) % 10 := by
      simpa only [bl20] using row_ng B (L + 1) 20 hB (by omega) hB0
    have hb := bbit 21
    rw [b20] at he
    omega
  have cl21 : carry C 21 = 0 := by
    have hb := bbit 21
    rw [row_low C 20, c20, cl20]
    omega
  have qh22 : carry q (L - 22) = (q 22 + carry q (L - 23)) / 10 :=
    row_high q L 22 hq (by omega)
  have qh21 : carry q (L - 21) =
      (q 21 + (q 22 + carry q (L - 23)) / 10) / 10 := by
    have he := row_high q L 21 hq (by omega)
    rw [qh22] at he
    exact he
  have ql22 : carry q 22 = (q 21 + 1) / 10 := by
    rw [row_low q 21, ql21]
  have bl22 : carry B 22 = (B 21 + 1) / 10 := by
    rw [row_low B 21, bl21]
  have cl22 : carry C 22 = C 21 / 10 := by
    rw [row_low C 21, cl21, Nat.add_zero]
  have bh22 : carry B ((L + 1) - 22) =
      (B 22 + carry B ((L + 1) - 23)) / 10 :=
    row_high B (L + 1) 22 hB (by omega)
  have ch22 : carry C ((L + 1) - 22) =
      (C 22 + carry C ((L + 1) - 23)) / 10 :=
    row_high C (L + 1) 22 hC (by omega)
  have eb21 : B 21 = (q 21 + 1) % 10 +
      (12 + (q 21 + (q 22 + carry q (L - 23)) / 10) / 10) % 10 := by
    have he := row_grow q L 20 hq (by omega) hg
    rw [ql21, h20, qh21] at he
    exact he
  have eb22 : B 22 = (q 22 + (q 21 + 1) / 10) % 10 +
      (q 21 + (q 22 + carry q (L - 23)) / 10) % 10 := by
    have he := row_grow q L 21 hq (by omega) hg
    rw [ql22, qh22] at he
    exact he
  have ec21 : C 21 = (B 21 + 1) % 10 +
      (B 21 + (B 22 + carry B ((L + 1) - 23)) / 10) % 10 := by
    have he := row_ng B (L + 1) 21 hB (by omega) hB0
    rw [bl21, bh22] at he
    exact he
  have ec22 : C 22 = (B 22 + (B 21 + 1) / 10) % 10 +
      (B 22 + carry B ((L + 1) - 23)) % 10 := by
    have he := row_ng B (L + 1) 22 hB (by omega) hB0
    rw [bl22] at he
    exact he
  have ed21 : C 21 % 10 +
      (C 21 + (C 22 + carry C ((L + 1) - 23)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 21 hC (by omega) hC0
    simp only [cl21, Nat.add_zero, ch22] at he
    rw [← he]
    exact hsmall 21 (by omega)
  have ed22 : (C 22 + C 21 / 10) % 10 +
      (C 22 + carry C ((L + 1) - 23)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 22 hC (by omega) hC0
    rw [cl22] at he
    rw [← he]
    exact hsmall 22 (by omega)
  have b21 : B 21 = 4 := by
    have hb := qbit 23
    rw [h21, h22] at eb21
    omega
  have b22 : B 22 = 9 := by
    have hb := qbit 23
    rw [h21, h22] at eb22
    omega
  have ql23 : carry q 23 = 1 := by
    rw [row_low q 22, h22, ql22, h21]
  have qh23 : carry q (L - 23) =
      (q 23 + carry q (L - 24)) / 10 :=
    row_high q L 23 hq (by omega)
  have eb23 : B 23 = (q 23 + 1) % 10 +
      (17 + (q 23 + carry q (L - 24)) / 10) % 10 := by
    have he := row_grow q L 22 hq (by omega) hg
    rw [ql23, h22, qh23] at he
    exact he
  have bh23 : carry B ((L + 1) - 23) =
      (B 23 + carry B ((L + 1) - 24)) / 10 :=
    row_high B (L + 1) 23 hB (by omega)
  have c21raw : C 21 = 9 + carry B ((L + 1) - 23) := by
    have hb := bbit 23
    rw [b21, b22] at ec21
    omega
  have c22raw : C 22 = 9 + (9 + carry B ((L + 1) - 23)) % 10 := by
    rw [b21, b22] at ec22
    exact ec22
  have bh23one : carry B ((L + 1) - 23) = 1 := by
    have hb := bbit 23
    have hc := cbit 23
    by_cases hone : carry B ((L + 1) - 23) = 1
    · exact hone
    · have hz : carry B ((L + 1) - 23) = 0 := by omega
      rw [c21raw, c22raw, hz] at ed22
      omega
  have c21 : C 21 = 10 := by
    rw [c21raw, bh23one]
  have c22 : C 22 = 9 := by
    rw [c22raw, bh23one]
  have bl23 : carry B 23 = 0 := by
    rw [row_low B 22, b22, bl22, b21]
  have cl23 : carry C 23 = 1 := by
    rw [row_low C 22, c22, cl22, c21]

  have ec23 : C 23 = B 23 % 10 +
      (B 23 + carry B ((L + 1) - 24)) % 10 := by
    simpa only [bl23, Nat.add_zero] using row_ng B (L + 1) 23 hB (by omega) hB0
  have ed23 : (C 23 + 1) % 10 +
      (C 23 + carry C ((L + 1) - 24)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 23 hC (by omega) hC0
    rw [cl23] at he
    rw [← he]
    exact hsmall 23 (by omega)
  have b23lower : 9 ≤ B 23 := by
    have hb := bbit 24
    rw [bh23] at bh23one
    omega
  have reject : q 23 = 5 ∨ q 23 = 9 ∨ q 23 = 14 → False := by
    intro hqbad
    exact future_three_values_impossible (q 23) (carry q (L - 24))
      (carry B ((L + 1) - 24)) (carry C ((L + 1) - 24)) (B 23) (C 23)
      (qbit 24) (bbit 24) (cbit 24) hqbad eb23 ec23 b23lower ed23
  exact ⟨fun h => reject (Or.inl h),
    fun h => reject (Or.inr (Or.inl h)),
    fun h => reject (Or.inr (Or.inr h))⟩

#print axioms seventeen_future_three_exclusions

theorem surviving_eleven_rows
    (p u t r q a b c : Nat)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hU : 1 = (u + a) / 10)
    (hT : 1 = (t + b) / 10)
    (hR : 0 = (r + c) / 10)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) (hNotZero : q ≠ 0)
    (hNotU14 : u ≠ 14) (hNot3 : q ≠ 3) (hNot4 : q ≠ 4)
    (hNot13 : q ≠ 13) (hNot18 : q ≠ 18)
    (hNot5 : q ≠ 5) (hNot9 : q ≠ 9) (hNot14 : q ≠ 14) :
    (p = 9 ∧ u = 9 ∧ t = 9 ∧ r = 0 ∧ q = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 1 ∧ q = 2 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 6 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 7 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 4 ∧ q = 8 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 5 ∧ q = 10 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 6 ∧ q = 12 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 7 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 8 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 8 ∧ q = 17 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
  have hP : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hP with hP | hP | hP | hP | hP | hP | hP | hP <;>
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst p a b c <;> subst u t r q <;> omega

#print axioms surviving_eleven_rows
end P196.Research.SeventeenSurvivingRows
