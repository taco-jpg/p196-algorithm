import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion

/-!
SOURCE_ONLY_UNCOMPILED original196 successor.
The entire prior conclusion is retained. The three local component theorems were checked separately
by compilation, official replay and imported literal audits; those component results do not compile
or admit this full original196 consumer or any pending ancestor. Its SAME predecessor witnesses
are projected from the unchanged parent conclusion.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenSurvivingRows
open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined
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

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_growing_data
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) ∧
    (∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) j ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hB : Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) := by
    have h := NormalizationBridge.canonical_admissible
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    simpa only [← hBrow] using h
  have hsmall := canonical_three_nongrowth_small
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7
  exact ⟨hB, by simpa only [← hBrow] using hsmall⟩

private theorem future_three_values_impossible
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

private theorem seventeen_future_three_exclusions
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

private theorem surviving_eleven_rows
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
  have hP : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by
    clear hu ha hb hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hpLo hpHi hu hb hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14 hP
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hpLo hpHi hu ha hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14 hP hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hpLo hpHi hu ha hb _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14 hP hA hB
    omega
  rcases hP with hP | hP | hP | hP | hP | hP | hP | hP <;>
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst p a b c <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hu <;> subst u <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at ht <;> subst t <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hr <;> subst r <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hq <;> subst q <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
      not_true_eq_false, not_false_eq_true, true_and, and_true,
      false_and, and_false, true_or, or_true, false_or, or_false] at *
  all_goals omega

private theorem seventeen_future_nonzero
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
    q 23 ≠ 0 := by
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
  intro hz
  have hb := qbit 24
  rw [hz] at eb23
  omega

private theorem actual_surviving_eleven_rows
    (U : Nat → Nat) (L p : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hL : 26 ≤ L)
    (hpLow : 2 ≤ p) (hpHigh : p ≤ 9)
    (hU23 : U 23 = (p + 1) % 10 + 9)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hUh23 : carry U (L - 23) = 1)
    (hTh23 : carry (T U L) (L - 23) = 1)
    (hRh23 : carry (R U L) (L - 23) = 0)
    (hNotZero : Q U L 23 ≠ 0)
    (hNotU14 : U 23 ≠ 14) (hNot3 : Q U L 23 ≠ 3)
    (hNot4 : Q U L 23 ≠ 4) (hNot13 : Q U L 23 ≠ 13)
    (hNot18 : Q U L 23 ≠ 18)
    (hNot5 : Q U L 23 ≠ 5) (hNot9 : Q U L 23 ≠ 9)
    (hNot14 : Q U L 23 ≠ 14) :
    (p = 9 ∧ U 23 = 9 ∧ T U L 23 = 9 ∧ R U L 23 = 0 ∧ Q U L 23 = 1 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 1) ∨
    (p = 5 ∧ U 23 = 15 ∧ T U L 23 = 10 ∧ R U L 23 = 1 ∧ Q U L 23 = 2 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 0) ∨
    (p = 5 ∧ U 23 = 15 ∧ T U L 23 = 11 ∧ R U L 23 = 3 ∧ Q U L 23 = 6 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 0) ∨
    (p = 5 ∧ U 23 = 15 ∧ T U L 23 = 11 ∧ R U L 23 = 3 ∧ Q U L 23 = 7 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 1) ∨
    (p = 5 ∧ U 23 = 15 ∧ T U L 23 = 11 ∧ R U L 23 = 4 ∧ Q U L 23 = 8 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 0) ∨
    (p = 6 ∧ U 23 = 16 ∧ T U L 23 = 12 ∧ R U L 23 = 5 ∧ Q U L 23 = 10 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 0) ∨
    (p = 6 ∧ U 23 = 16 ∧ T U L 23 = 12 ∧ R U L 23 = 5 ∧ Q U L 23 = 11 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 1) ∨
    (p = 6 ∧ U 23 = 16 ∧ T U L 23 = 12 ∧ R U L 23 = 6 ∧ Q U L 23 = 12 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 0) ∨
    (p = 6 ∧ U 23 = 16 ∧ T U L 23 = 13 ∧ R U L 23 = 7 ∧ Q U L 23 = 15 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 1) ∨
    (p = 6 ∧ U 23 = 16 ∧ T U L 23 = 13 ∧ R U L 23 = 8 ∧ Q U L 23 = 16 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 0) ∨
    (p = 6 ∧ U 23 = 16 ∧ T U L 23 = 13 ∧ R U L 23 = 8 ∧ Q U L 23 = 17 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 1) := by
  have hUl22 := row_bit U L 22 hU (by omega)
  have hTl22 := row_bit (T U L) L 22 hT (by omega)
  have hRl22 := row_bit (R U L) L 22 hR (by omega)
  have hUl23 : carry U 23 = 0 := by
    rw [row_low U 22, hU22]
    omega
  have hTl23 : carry (T U L) 23 = 1 := by
    rw [row_low (T U L) 22, hT22]
    omega
  have hRl23 : carry (R U L) 23 = 0 := by
    rw [row_low (R U L) 22, hR22]
    omega
  have huHigh : 1 = (U 23 + carry U (L - 24)) / 10 := by
    have he := row_high U L 23 hU (by omega)
    rw [hUh23] at he
    exact he
  have htHigh : 1 = (T U L 23 + carry (T U L) (L - 24)) / 10 := by
    have he := row_high (T U L) L 23 hT (by omega)
    rw [hTh23] at he
    exact he
  have hrHigh : 0 = (R U L 23 + carry (R U L) (L - 24)) / 10 := by
    have he := row_high (R U L) L 23 hR (by omega)
    rw [hRh23] at he
    exact he
  have et23 : T U L 23 = U 23 % 10 + (U 23 + carry U (L - 24)) % 10 := by
    simpa only [T, hUl23, Nat.add_zero] using row_ng U L 23 hU (by omega) hcU
  have er23 : R U L 23 = (T U L 23 + 1) % 10 +
      (T U L 23 + carry (T U L) (L - 24)) % 10 := by
    simpa only [R, hTl23] using row_ng (T U L) L 23 hT (by omega) hcT
  have eq23 : Q U L 23 = R U L 23 % 10 +
      (R U L 23 + carry (R U L) (L - 24)) % 10 := by
    simpa only [Q, hRl23, Nat.add_zero] using row_ng (R U L) L 23 hR (by omega) hcR
  exact surviving_eleven_rows p (U 23) (T U L 23) (R U L 23) (Q U L 23)
    (carry U (L - 24)) (carry (T U L) (L - 24)) (carry (R U L) (L - 24))
    hpLow hpHigh hU23
    (row_bit U L (L - 24) hU (Nat.sub_le L 24))
    (row_bit (T U L) L (L - 24) hT (Nat.sub_le L 24))
    (row_bit (R U L) L (L - 24) hR (Nat.sub_le L 24))
    huHigh htHigh hrHigh et23 er23 eq23 hNotZero
    hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_surviving_rows
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    (
    (
(
(
    (
(
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ((OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1) ∧
      QFourTwelfthSupport (columnSum d L 10) (columnSum d L 11)
        (Q (columnSum d L) L 11)
        (carry (columnSum d L) (L - 12))
        (carry (T (columnSum d L) L) (L - 12))
        (carry (R (columnSum d L) L) (L - 12)))) ∧
    SeventeenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9) ∧
    TwelveSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → FourteenTwoColumnPlateau (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenThirdColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenFourthColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 11 ∧ Q (columnSum d L) L 14 ≠ 13 ∧
      (columnSum d L 14 = 3 →
        (Q (columnSum d L) L 14 = 14 ∨ Q (columnSum d L) L 14 = 15 ∨
          Q (columnSum d L) L 14 = 16 ∨ Q (columnSum d L) L 14 = 18) ∧
        9 ≤ columnSum d L 15 ∧
        (carry (columnSum d L) (L - 15) = 0 →
          columnSum d L 15 = 9 ∧ T (columnSum d L) L 15 = 18 ∧
          16 ≤ R (columnSum d L) L 15 ∧ R (columnSum d L) L 15 ≤ 17 ∧
          carry (T (columnSum d L) L) (L - 15) = 1 ∧
          carry (R (columnSum d L) L) (L - 15) = 1 ∧
          Q (columnSum d L) L 14 = 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      carry (columnSum d L) (L - 15) = 1 ∧
      Q (columnSum d L) L 14 ≠ 14 ∧
      (Q (columnSum d L) L 14 = 15 ∨ Q (columnSum d L) L 14 = 16 ∨
        Q (columnSum d L) L 14 = 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      18 ≤ L ∧
      carry (columnSum d L) 15 = 0 ∧
      carry (T (columnSum d L) L) 15 = 0 ∧
      carry (R (columnSum d L) L) 15 = 1 ∧
      columnSum d L 15 ≠ 15 ∧ columnSum d L 15 ≠ 16 ∧
      (Q (columnSum d L) L 14 = 15 →
        10 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 12) ∧
      (Q (columnSum d L) L 14 = 16 →
        columnSum d L 15 = 9 ∨ (12 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 14)) ∧
      (Q (columnSum d L) L 14 = 18 →
        columnSum d L 15 = 9 ∨ columnSum d L 15 = 14 ∨
          columnSum d L 15 = 17 ∨ columnSum d L 15 = 18) ∧
      (columnSum d L 15 = 9 → T (columnSum d L) L 15 = 9 ∧
        ((Q (columnSum d L) L 14 = 16 ∧ R (columnSum d L) L 15 = 18 ∧
          carry (T (columnSum d L) L) (L - 16) = 0 ∧
          (Q (columnSum d L) L 15 = 17 ∨ Q (columnSum d L) L 15 = 18)) ∨
         (Q (columnSum d L) L 14 = 18 ∧ R (columnSum d L) L 15 = 9 ∧
          carry (T (columnSum d L) L) (L - 16) = 1 ∧
          carry (R (columnSum d L) L) (L - 16) = 1 ∧ Q (columnSum d L) L 15 = 0))) ∧
      (columnSum d L 15 = 9 → 9 ≤ columnSum d L 16) ∧
      (10 ≤ columnSum d L 15 → columnSum d L 16 ≤ columnSum d L 15))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      20 ≤ L ∧
      Q (columnSum d L) L 14 = 18 ∧ Q (columnSum d L) L 15 = 0 ∧
      columnSum d L 16 = 18 ∧ T (columnSum d L) L 16 = 17 ∧
      R (columnSum d L) L 16 = 14 ∧ Q (columnSum d L) L 16 = 9 ∧
      carry (columnSum d L) (L - 17) = 1 ∧
      carry (T (columnSum d L) L) (L - 17) = 0 ∧
      carry (R (columnSum d L) L) (L - 17) = 0 ∧
      carry (Q (columnSum d L) L) (L - 17) = 0 ∧
      columnSum d L 17 = 10 ∧ T (columnSum d L) L 17 = 1 ∧
      R (columnSum d L) L 17 = 3 ∧
      (Q (columnSum d L) L 17 = 7 ∨ Q (columnSum d L) L 17 = 8) ∧
      carry (columnSum d L) (L - 18) = 0 ∧
      carry (T (columnSum d L) L) (L - 18) = 0 ∧
      Q (columnSum d L) L 17 = 7 + carry (R (columnSum d L) L) (L - 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        21 ≤ L ∧ columnSum d L 18 = 1 ∧ T (columnSum d L) L 18 = 4 ∧
        (R (columnSum d L) L 18 = 8 ∨ R (columnSum d L) L 18 = 9) ∧
        (Q (columnSum d L) L 18 = 16 ∨ Q (columnSum d L) L 18 = 17 ∨
          Q (columnSum d L) L 18 = 18) ∧
        carry (columnSum d L) (L - 19) = 1 ∧ 9 ≤ columnSum d L 19) ∧
      (Q (columnSum d L) L 17 = 8 →
        (columnSum d L 18 = 2 ∧ T (columnSum d L) L 18 = 5 ∧
          R (columnSum d L) L 18 = 10 ∧ Q (columnSum d L) L 18 = 1) ∨
        (columnSum d L 18 = 3 ∧ T (columnSum d L) L 18 = 7 ∧
          R (columnSum d L) L 18 = 15 ∧ Q (columnSum d L) L 18 = 10)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        22 ≤ L ∧ Q (columnSum d L) L 18 ≠ 16 ∧
        SevenNineteenthRows (Q (columnSum d L) L 18)
          (columnSum d L 19) (T (columnSum d L) L 19) (R (columnSum d L) L 19)
          (Q (columnSum d L) L 19) (carry (columnSum d L) (L - 20))
          (carry (T (columnSum d L) L) (L - 20)) (carry (R (columnSum d L) L) (L - 20))) ∧
      (Q (columnSum d L) L 17 = 8 →
        carry (columnSum d L) 19 = 0 ∧ carry (T (columnSum d L) L) 19 = 0 ∧
        carry (R (columnSum d L) L) 19 = 1 ∧
        (columnSum d L 18 = 2 →
          2 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 4 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 0 ∧
          carry (R (columnSum d L) L) (L - 19) = 1) ∧
        (columnSum d L 18 = 3 →
          4 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 7 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 1 ∧
          carry (R (columnSum d L) L) (L - 19) = 0)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      23 ≤ L ∧ columnSum d L 20 ≠ 10 ∧
      (columnSum d L 20 = 9 ∨
        (11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 9 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 14 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 13)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      TwentiethMiddleRows
        (columnSum d L 20) (Q (columnSum d L) L 19) (Q (columnSum d L) L 20)
        (carry (columnSum d L) (L - 21))
        (carry (T (columnSum d L) L) (L - 21))
        (carry (R (columnSum d L) L) (L - 21)) ∧
      (columnSum d L 20 = 11 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 11) ∧
      (columnSum d L 20 = 12 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 12) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 6 →
        columnSum d L 21 = 3 ∧ T (columnSum d L) L 21 = 7 ∧
        R (columnSum d L) L 21 = 15 ∧ Q (columnSum d L) L 21 = 12 ∧
        carry (columnSum d L) (L - 22) = 0 ∧
        carry (T (columnSum d L) L) (L - 22) = 1 ∧
        carry (R (columnSum d L) L) (L - 22) = 1) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 10 →
        11 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 13))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 = 11 → Q (columnSum d L) L 20 = 12 →
      (columnSum d L 21 = 7 ∨ columnSum d L 21 = 8) ∧
      ElevenTwelveNextRows
        (columnSum d L 21)
        (T (columnSum d L) L 21)
        (R (columnSum d L) L 21)
        (Q (columnSum d L) L 21)
        (carry (columnSum d L) (L - 22))
        (carry (T (columnSum d L) L) (L - 22))
        (carry (R (columnSum d L) L) (L - 22)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 →
      26 ≤ L ∧
      ElevenTwelveRefinedRows (columnSum d L 21) (Q (columnSum d L) L 21)
        (columnSum d L 22) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 →
      Q (columnSum d L) L 21 = 10 →
      columnSum d L 21 = 8 ∧ columnSum d L 22 = 6 ∧
      carry (columnSum d L) (L - 23) = 1 ∧ T (columnSum d L) L 22 = 13 ∧
      ((R (columnSum d L) L 22 = 7 ∧ Q (columnSum d L) L 22 = 15 ∧
          carry (T (columnSum d L) L) (L - 23) = 0 ∧
          carry (R (columnSum d L) L) (L - 23) = 0) ∨
       (R (columnSum d L) L 22 = 8 ∧ Q (columnSum d L) L 22 = 17 ∧
          carry (T (columnSum d L) L) (L - 23) = 1 ∧
          carry (R (columnSum d L) L) (L - 23) = 0) ∨
       (R (columnSum d L) L 22 = 8 ∧ Q (columnSum d L) L 22 = 18 ∧
          carry (T (columnSum d L) L) (L - 23) = 1 ∧
          carry (R (columnSum d L) L) (L - 23) = 1)) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 ≠ 15 ∧
      (R (columnSum d L) L 22 = 8 ∧
        carry (T (columnSum d L) L) (L - 23) = 1 ∧
        ((Q (columnSum d L) L 22 = 17 ∧ carry (R (columnSum d L) L) (L - 23) = 0) ∨
         (Q (columnSum d L) L 22 = 18 ∧ carry (R (columnSum d L) L) (L - 23) = 1))) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      columnSum d L 23 ≠ 14 ∧ Q (columnSum d L) L 23 ≠ 3 ∧
      Q (columnSum d L) L 23 ≠ 4 ∧ Q (columnSum d L) L 23 ≠ 13 ∧
      Q (columnSum d L) L 23 ≠ 18)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23 ∧
        ((columnSum p W 23 = 9 ∧ columnSum d L 23 = 9 ∧ T (columnSum d L) L 23 = 9 ∧ R (columnSum d L) L 23 = 0 ∧ Q (columnSum d L) L 23 = 1 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 10 ∧ R (columnSum d L) L 23 = 1 ∧ Q (columnSum d L) L 23 = 2 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 6 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 7 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 4 ∧ Q (columnSum d L) L 23 = 8 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 10 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 11 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 6 ∧ Q (columnSum d L) L 23 = 12 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 7 ∧ Q (columnSum d L) L 23 = 15 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 16 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 17 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1))) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious :=
    P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hExisting := hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hMirrorPrevious := hPrevious.1
  clear hPrevious
  have hMiddleRows :=
    (hMirrorPrevious.1.1.1.1.2 hUten hU14 hU15 hQ17seven hQ18seventeen).1
  have hBase := hMirrorPrevious.1.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve hQ21ten
  have hState : columnSum d L 22 = 6 ∧
      carry (columnSum d L) (L - 23) = 1 ∧ T (columnSum d L) L 22 = 13 :=
    ⟨hBase.2.1, hBase.2.2.1, hBase.2.2.2.1⟩
  clear hBase
  have hCurrent := hMirrorPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve hQ21ten
  clear hMirrorPrevious
  have hQ19 : Q (columnSum d L) L 19 = 16 := by
    clear hExisting hCurrent hState hcan hcU hcT hcR hQ hg h0 h1 h2 hpal
      hQone hUthree hUfour hUfive hUseven hUeight hUnine hUten hU14 hU15
      hQ17seven hQ18seventeen hQ21ten hQ22seventeen
    unfold TwentiethMiddleRows at hMiddleRows
    omega
  clear hMiddleRows
  obtain ⟨_, hTwo, a, p, V, W, hFrame, hMirror, hP23lower⟩ := hCurrent
  obtain ⟨ha, hp, hV24, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
      hA20, hAl21, hAh21, hA21add, hP20, hP21eq, hAl22, hPl22⟩ := hFrame
  obtain ⟨hA0, hP0, hA21, hP21, hP22, hPh22, hPl23, hPh23,
      hA22, hAl23, hP23upper, hU23, hU23lower⟩ := hMirror
  have hL26 : 26 ≤ L := by omega
  have hRh23 : carry (R (columnSum d L) L) (L - 23) = 0 := by
    rcases hTwo.2.2 with ⟨_, hBit⟩ | ⟨h18, _⟩
    · exact hBit
    · exact False.elim ((by decide : (17 : Nat) ≠ 18) (hQ22seventeen.symm.trans h18))
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hTad : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hUad
  have hRad : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
  have hQad : Admissible L (Q (columnSum d L) L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hRad
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hFuture := seventeen_future_three_exclusions (Q (columnSum d L) L) L
    hQad hB (Nat.le_trans (by decide) hL26) hg h0 h1 hsmall
    hQ18seventeen hQ19 hQ20twelve hQ21ten hQ22seventeen
  have hNotZero := seventeen_future_nonzero (Q (columnSum d L) L) L
    hQad hB (Nat.le_trans (by decide) hL26) hg h0 h1 hsmall
    hQ18seventeen hQ19 hQ20twelve hQ21ten hQ22seventeen
  have hRows := actual_surviving_eleven_rows (columnSum d L) L (columnSum p W 23)
    hUad hTad hRad hcU hcT hcR hL26 hP23lower hP23upper hU23
    hState.1 hState.2.2 hTwo.1 hState.2.1 hTwo.2.1 hRh23 hNotZero
    hExisting.1 hExisting.2.1 hExisting.2.2.1 hExisting.2.2.2.1 hExisting.2.2.2.2
    hFuture.1 hFuture.2.1 hFuture.2.2
  refine ⟨hFuture.1, hFuture.2.1, hFuture.2.2, a, p, V, W, ?_, ?_, hP23lower, hRows⟩
  · exact ⟨ha, hp, hV24, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
      hA20, hAl21, hAh21, hA21add, hP20, hP21eq, hAl22, hPl22⟩
  · exact ⟨hA0, hP0, hA21, hP21, hP22, hPh22, hPl23, hPh23,
      hA22, hAl23, hP23upper, hU23, hU23lower⟩

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_surviving_rows
end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenSurvivingRows
