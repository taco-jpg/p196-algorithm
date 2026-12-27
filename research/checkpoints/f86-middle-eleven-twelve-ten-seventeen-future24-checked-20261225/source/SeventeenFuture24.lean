import SeventeenColumn24Scalar
import SeventeenTargetRows

namespace P196.Research.SeventeenFuture24
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenColumn24 P196.Research.SeventeenTargetRows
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

theorem seventeen_future24_exclusions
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
    q 23 ≠ 0 ∧
    (q 23 = 3 → q 24 ≠ 9) ∧
    (q 23 = 4 → ¬ (q 24 = 0 ∨ q 24 = 1 ∨ (14 ≤ q 24 ∧ q 24 ≤ 18))) ∧
    (q 23 = 13 → ¬ (2 ≤ q 24 ∧ q 24 ≤ 17)) ∧
    (q 23 = 18 → q 24 ≠ 18) := by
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
  have ql24 : carry q 24 = (q 23 + 1) / 10 := by
    rw [row_low q 23, ql23]
  have qh24 : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
    row_high q L 24 hq (by omega)
  have bl24 : carry B 24 = B 23 / 10 := by
    rw [row_low B 23, bl23, Nat.add_zero]
  have bh24 : carry B ((L + 1) - 24) =
      (B 24 + carry B ((L + 1) - 25)) / 10 :=
    row_high B (L + 1) 24 hB (by omega)
  have cl24 : carry C 24 = (C 23 + 1) / 10 := by
    rw [row_low C 23, cl23]
  have ch24 : carry C ((L + 1) - 24) =
      (C 24 + carry C ((L + 1) - 25)) / 10 :=
    row_high C (L + 1) 24 hC (by omega)
  have eb24 : B 24 = (q 24 + (q 23 + 1) / 10) % 10 +
      (q 23 + carry q (L - 24)) % 10 := by
    simpa only [ql24] using row_grow q L 23 hq (by omega) hg
  have ec23 : C 23 = B 23 % 10 +
      (B 23 + carry B ((L + 1) - 24)) % 10 := by
    simpa only [bl23, Nat.add_zero] using row_ng B (L + 1) 23 hB (by omega) hB0
  have ec24 : C 24 = (B 24 + B 23 / 10) % 10 +
      (B 24 + carry B ((L + 1) - 25)) % 10 := by
    simpa only [bl24] using row_ng B (L + 1) 24 hB (by omega) hB0
  have ed23 : (C 23 + 1) % 10 +
      (C 23 + carry C ((L + 1) - 24)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 23 hC (by omega) hC0
    rw [cl23] at he
    rw [← he]
    exact hsmall 23 (by omega)
  have ed24 : (C 24 + (C 23 + 1) / 10) % 10 +
      (C 24 + carry C ((L + 1) - 25)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 24 hC (by omega) hC0
    rw [cl24] at he
    rw [← he]
    exact hsmall 24 (by omega)
  have b23lower : 9 ≤ B 23 := by
    have hb := bbit 24
    rw [bh23] at bh23one
    omega
  have hNotZero : q 23 ≠ 0 := by
    intro hz
    have hb := qbit 24
    rw [hz] at eb23
    omega
  refine ⟨hNotZero, ?_, ?_, ?_, ?_⟩
  · intro h3 h9
    have b23 : B 23 = 11 := by
      have hb := qbit 24
      have hcut : (3 + carry q (L - 24)) / 10 = 0 := by omega
      rw [h3, hcut] at eb23
      exact eb23
    have eb24' : B 24 = 9 + (3 + (9 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h3, h9, qh24] using eb24
    have bRange : 12 ≤ B 24 ∧ B 24 ≤ 13 := by
      have hd := qbit 25
      have hcut : (9 + carry q (L - 25)) / 10 ≤ 1 := by omega
      have hsm : 3 + (9 + carry q (L - 25)) / 10 < 10 := by omega
      rw [Nat.mod_eq_of_lt hsm] at eb24'
      omega
    have bh24one : carry B ((L + 1) - 24) = 1 := by
      have hb := bbit 25
      rw [bh24]
      omega
    have c23 : C 23 = 3 := by
      rw [b23, bh24one] at ec23
      exact ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed24' : C 24 % 10 + (C 24 + carry C ((L + 1) - 25)) % 10 ≤ 9 := by
      simpa only [c23, Nat.add_zero] using ed24
    exact future_three_nine_impossible
      (carry q (L - 25)) (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      (B 24) (C 24) (qbit 25) (bbit 25) (cbit 25) eb24' ec24' ed24'
  · intro h4 hRange
    have b23 : B 23 = 12 := by
      have hb := qbit 24
      have hcut : (4 + carry q (L - 24)) / 10 = 0 := by omega
      rw [h4, hcut] at eb23
      exact eb23
    have eb24' : B 24 = q 24 % 10 +
        (4 + (q 24 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h4, qh24, Nat.add_zero] using eb24
    have bLower : 3 ≤ B 24 := future_four_b24_lower (q 24) (carry q (L - 25))
      (B 24) (qbit 25) hRange eb24'
    have ec23' : C 23 = 12 % 10 +
        (12 + (B 24 + carry B ((L + 1) - 25)) / 10) % 10 := by
      simpa only [b23, bh24] using ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed23' : (C 23 + 1) % 10 +
        (C 23 + (C 24 + carry C ((L + 1) - 25)) / 10) % 10 ≤ 9 := by
      simpa only [ch24] using ed23
    exact future_twelve_lower_three_impossible (B 24) (C 23) (C 24)
      (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      bLower (hB.2.2.1 24 (by omega)) (bbit 25) (cbit 25) ec23' ec24' ed23' ed24
  · intro h13 hRange
    have b23 : B 23 = 12 := by
      have hb := qbit 24
      have hcut : (13 + carry q (L - 24)) / 10 = 1 := by omega
      rw [h13, hcut] at eb23
      exact eb23
    have eb24' : B 24 = (q 24 + 1) % 10 +
        (13 + (q 24 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h13, qh24, Nat.add_zero] using eb24
    have bLower : 3 ≤ B 24 := future_thirteen_b24_lower (q 24) (carry q (L - 25))
      (B 24) (qbit 25) hRange.1 hRange.2 eb24'
    have ec23' : C 23 = 12 % 10 +
        (12 + (B 24 + carry B ((L + 1) - 25)) / 10) % 10 := by
      simpa only [b23, bh24] using ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed23' : (C 23 + 1) % 10 +
        (C 23 + (C 24 + carry C ((L + 1) - 25)) / 10) % 10 ≤ 9 := by
      simpa only [ch24] using ed23
    exact future_twelve_lower_three_impossible (B 24) (C 23) (C 24)
      (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      bLower (hB.2.2.1 24 (by omega)) (bbit 25) (cbit 25) ec23' ec24' ed23' ed24
  · intro h2318 h2418
    have b23 : B 23 = 17 := by
      have hb := qbit 24
      have hcut : (18 + carry q (L - 24)) / 10 = 1 := by omega
      rw [h2318, hcut] at eb23
      exact eb23
    have eb24' : B 24 = (18 + 1) % 10 +
        (18 + (18 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h2318, h2418, qh24] using eb24
    have ec23' : C 23 = 17 % 10 +
        (17 + (B 24 + carry B ((L + 1) - 25)) / 10) % 10 := by
      simpa only [b23, bh24] using ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed23' : (C 23 + 1) % 10 +
        (C 23 + (C 24 + carry C ((L + 1) - 25)) / 10) % 10 ≤ 9 := by
      simpa only [ch24] using ed23
    exact future_eighteen_eighteen_impossible
      (carry q (L - 25)) (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      (B 24) (C 23) (C 24) (qbit 25) (bbit 25) (cbit 25) eb24' ec23' ec24' ed23'

#print axioms seventeen_future24_exclusions
end P196.Research.SeventeenFuture24
