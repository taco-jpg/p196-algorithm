import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

/-!
The first reset after the genuine source 1/0 cut at column 3.
Under the SAME bad-order departure j<m, a source-nine pause at 3 is
excluded using the retained P/Q/Z/Y/A maps. Both reflected bits in
the surviving reset remain explicit.
SOURCE_ONLY_UNCOMPILED. No actual196 order theorem is asserted.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

set_option autoImplicit false
set_option Elab.async false

/-- The complete weighted balance after eliminating the intermediate
P/Q/Z/Y coefficients from the five SAME row equations. Every carry
remains its literal function on its actual width. -/
def EarlierBandEquation (S P Q Z Y A : Nat → Nat) (K i : Nat) : Prop :=
  A i +
      80 * (carry S (i + 1) + backCarry S K i +
        carry S i + backCarry S K (i - 1)) +
      40 * (backCarry P K i + backCarry P K (i - 1)) +
      40 * (carry Q (i + 1) + backCarry Q K (i - 1)) +
      20 * (carry Z (i + 1) + backCarry Z (K + 1) i) +
      10 * (carry Y (i + 1) + backCarry Y (K + 1) i) =
    16 * (S i + S (i - 1)) +
      8 * (carry S i + backCarry S K (i + 1) +
        carry S (i - 1) + backCarry S K i) +
      4 * (backCarry P K (i + 1) + backCarry P K i) +
      4 * (carry Q i + backCarry Q K i) +
      2 * (carry Z i + backCarry Z (K + 1) (i + 1)) +
      carry Y i + backCarry Y (K + 1) (i + 1)

private theorem ports (q : Nat → Nat) (H i : Nat)
    (ha : Admissible H q) (hi : i < H) :
    carry q (i + 1) ≤ 1 ∧ backCarry q H (i + 1) ≤ 1 ∧
    10 * carry q (i + 1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 9 + 10 * carry q (i + 1) ∧
    10 * backCarry q H i ≤ q i + backCarry q H (i + 1) ∧
    q i + backCarry q H (i + 1) ≤ 9 + 10 * backCarry q H i := by
  have cb := carry_bounded q H ha.2.2.1
  have el := column_equation q i
  have ol := output_bounded q i
  have eh := column_equation q (H - 1 - i)
  have oh := output_bounded q (H - 1 - i)
  have hs := ha.2.2.2.1 i hi
  have ix : H - 1 - i + 1 = H - i := by omega
  have inner : H - 1 - i = H - (i + 1) := by omega
  rw [ix, ← hs] at eh
  rw [inner] at eh oh
  refine ⟨cb (i + 1) (by omega), cb (H - (i + 1)) (by omega),
    by omega, by omega, ?_, ?_⟩
  · change 10 * carry q (H - i) ≤ q i + carry q (H - (i + 1))
    omega
  · change q i + carry q (H - (i + 1)) ≤ 9 + 10 * carry q (H - i)
    omega

private theorem ng (q p : Nat → Nat) (H i : Nat)
    (ha : Admissible H q) (hc : carry q H = 0)
    (hmap : ∀ r, r < H → nextColumns q H r = p r) (hi : i < H) :
    p i + 10 * (carry q (i + 1) + backCarry q H i) =
      2 * q i + carry q i + backCarry q H (i + 1) := by
  have h := next_column_no_overflow q H i hi ha.2.2.2.1 hc
  rw [hmap i hi] at h
  have ix : H - 1 - i = H - (i + 1) := by omega
  simpa only [backCarry, ix] using h

private theorem growing (q p : Nat → Nat) (H i : Nat)
    (ha : Admissible H q) (hc : carry q H = 1)
    (hmap : ∀ r, r < H + 1 → nextColumns q H r = p r)
    (hi0 : 0 < i) (hi : i < H) :
    p i + 10 * (carry q (i + 1) + backCarry q H (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q H i := by
  have h := next_column_overflow_interior q H i hi0 hi ha.2.2.2.1 hc
  rw [hmap i (by omega)] at h
  have ix : H - (i - 1) = H - i + 1 := by omega
  simpa only [backCarry, ix] using h

/-- A parameter-uniform residual equation on every pre-minimum cell.
On the retained A-nine band its A term is 9; at the old departure the
literal 4..8 term is retained. This is an equation, not a rank claim. -/
theorem earlier_band_equation
    (S P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ r, r < K → nextColumns S K r = P r)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hi3 : 3 ≤ i) (him : i < m) :
    EarlierBandEquation S P Q Z Y A K i := by
  have hmK := hFirst.valid
  have hiK : i < K := by omega
  have hip : i - 1 < K := by omega
  have ix : i - 1 + 1 = i := by omega
  have hp0 := hFirst.low_carries (i - 1) (by omega)
  have hp1 := hFirst.low_carries i (by omega)
  have hp2 := hFirst.low_carries (i + 1) (by omega)
  have es := ng S P K i hS hSng hSP hiK
  have esp := ng S P K (i - 1) hS hSng hSP hip
  have ep := ng P Q K i hRows.p_admissible hRows.p_nongrowth hRows.pw_columns hiK
  have epp := ng P Q K (i - 1) hRows.p_admissible hRows.p_nongrowth
    hRows.pw_columns hip
  have eq := growing Q Z K i hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by omega) hiK
  have ez := ng Z Y (K + 1) i hRows.z_admissible hRows.z_nongrowth
    hRows.zy_columns (by omega)
  have ey := ng Y A (K + 1) i hRows.y_admissible hRows.y_nongrowth
    hRows.ya_columns (by omega)
  rw [ix] at esp epp
  rw [hp1, hp2] at ep
  rw [hp0, hp1] at epp
  simp only [Nat.zero_add, Nat.add_zero] at ep epp
  unfold EarlierBandEquation
  omega

/-- Derived column-3 ports in the source-nine pause branch. -/
private theorem pause_column_three
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (h3K : 3 < K)
    (hP3 : P 3 = 9) (hPlo3 : carry P 3 = 0)
    (hPback : backCarry P K 3 = 0)
    (hQprev : Q 2 = 0) (hQlow : carry Q 3 = 0)
    (hQback : backCarry Q K 2 = 0)
    (hZlow : carry Z 3 = 1) (hZback : backCarry Z (K + 1) 3 = 0)
    (hYlow : carry Y 3 = 0) (hYback : backCarry Y (K + 1) 3 = 1) :
    carry P 4 = 0 ∧ backCarry P K 4 = 0 ∧ Q 3 = 18 ∧
      carry Q 4 = 1 ∧ backCarry Q K 3 = 1 ∧
      carry Z 4 = 1 ∧ backCarry Z (K + 1) 4 = 0 ∧
      carry Y 4 = 0 ∧ backCarry Y (K + 1) 4 = 1 ∧ A 3 = 9 := by
  have p3 := ports P K 3 hRows.p_admissible (by omega)
  have pq3 := ng P Q K 3 hRows.p_admissible hRows.p_nongrowth
    hRows.pw_columns (by omega)
  simp only [Nat.reduceAdd] at p3 pq3
  have hPlo4 : carry P 4 = 0 := by omega
  have hPb4 : backCarry P K 4 = 0 := by omega
  have hQ3 : Q 3 = 18 := by omega
  have q3 := ports Q K 3 hRows.w_admissible (by omega)
  have qz3 := growing Q Z K 3 hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at q3 qz3
  have hQlo4 : carry Q 4 = 1 := by omega
  have hQb3 : backCarry Q K 3 = 1 := by omega
  have hZ3 : Z 3 = 9 := by omega
  have z3 := ports Z (K + 1) 3 hRows.z_admissible (by omega)
  have zy3 := ng Z Y (K + 1) 3 hRows.z_admissible hRows.z_nongrowth
    hRows.zy_columns (by omega)
  simp only [Nat.reduceAdd] at z3 zy3
  have hZlo4 : carry Z 4 = 1 := by omega
  have hZb4 : backCarry Z (K + 1) 4 = 0 := by omega
  have hY3 : Y 3 = 9 := by omega
  have y3 := ports Y (K + 1) 3 hRows.y_admissible (by omega)
  have ya3 := ng Y A (K + 1) 3 hRows.y_admissible hRows.y_nongrowth
    hRows.ya_columns (by omega)
  simp only [Nat.reduceAdd] at y3 ya3
  have hYlo4 : carry Y 4 = 0 := by omega
  have hYb4 : backCarry Y (K + 1) 4 = 1 := by omega
  have hA3 : A 3 = 9 := by omega
  exact ⟨hPlo4, hPb4, hQ3, hQlo4, hQb3, hZlo4, hZb4,
    hYlo4, hYb4, hA3⟩

/-- Derived column-4 ports, retaining the already-proved source positivity. -/
private theorem pause_column_four
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (h4K : 4 < K)
    (hP4small : P 4 ≤ 9) (hP4positive : 1 ≤ P 4) (hA4small : A 4 ≤ 9)
    (hPlo4 : carry P 4 = 0) (hPb4 : backCarry P K 4 = 0)
    (hQ3 : Q 3 = 18) (hQlo4 : carry Q 4 = 1) (hQb3 : backCarry Q K 3 = 1)
    (hZlo4 : carry Z 4 = 1) (hZb4 : backCarry Z (K + 1) 4 = 0)
    (hYlo4 : carry Y 4 = 0) (hYb4 : backCarry Y (K + 1) 4 = 1) :
    carry P 5 = 0 ∧ backCarry P K 5 = 1 ∧ Q 4 = 9 ∧
      carry Q 5 = 1 ∧ backCarry Q K 4 = 1 ∧ backCarry Q K 5 = 1 ∧
      carry Z 5 = 1 ∧ backCarry Z (K + 1) 5 = 0 ∧
      backCarry Y (K + 1) 5 = 1 ∧ A 4 = 9 := by
  have p4 := ports P K 4 hRows.p_admissible (by omega)
  have pq4 := ng P Q K 4 hRows.p_admissible hRows.p_nongrowth
    hRows.pw_columns (by omega)
  have q4 := ports Q K 4 hRows.w_admissible (by omega)
  have qz4 := growing Q Z K 4 hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by decide) (by omega)
  have z4 := ports Z (K + 1) 4 hRows.z_admissible (by omega)
  have zy4 := ng Z Y (K + 1) 4 hRows.z_admissible hRows.z_nongrowth
    hRows.zy_columns (by omega)
  have y4 := ports Y (K + 1) 4 hRows.y_admissible (by omega)
  have ya4 := ng Y A (K + 1) 4 hRows.y_admissible hRows.y_nongrowth
    hRows.ya_columns (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at p4 pq4 q4 qz4 z4 zy4 y4 ya4
  have hPlo5 : carry P 5 = 0 := by omega
  have hZ4bound : Z 4 ≤ 9 := by omega
  have hY4bound : Y 4 ≤ 14 := by omega
  have hQ4 : Q 4 = 9 := by
    by_cases hlo : Q 4 ≤ 8
    · have hQl5 : carry Q 5 = 0 := by omega
      have hQb4 : backCarry Q K 4 = 0 := by omega
      have hQzero : Q 4 = 0 := by omega
      omega
    · by_cases heq : Q 4 = 9
      · exact heq
      · have hQ10 : 10 ≤ Q 4 := by omega
        have hQl5 : carry Q 5 = 1 := by omega
        have hQb4 : backCarry Q K 4 = 1 := by omega
        omega
  have hQlo5 : carry Q 5 = 1 := by omega
  have hQb4 : backCarry Q K 4 = 1 := by
    by_cases hb0 : backCarry Q K 4 = 0
    · have hZ48 : Z 4 = 8 := by omega
      have hZlo5 : carry Z 5 = 0 := by omega
      omega
    · omega
  have hQb5 : backCarry Q K 5 = 1 := by omega
  have hP4 : P 4 = 4 := by omega
  have hPb5 : backCarry P K 5 = 1 := by omega
  have hZ4 : Z 4 = 9 := by omega
  have hZlo5 : carry Z 5 = 1 := by omega
  have hZb5 : backCarry Z (K + 1) 5 = 0 := by omega
  have hY4 : Y 4 = 9 := by omega
  have hYlo5 : carry Y 5 = 0 := by omega
  have hYb5 : backCarry Y (K + 1) 5 = 1 := by omega
  have hA4 : A 4 = 9 := by omega
  exact ⟨hPlo5, hPb5, hQ4, hQlo5, hQb4, hQb5, hZlo5, hZb5,
    hYb5, hA4⟩

/-- The column-5 contradiction uses only the preceding derived ports. -/
private theorem pause_column_five_impossible
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (h5K : 5 < K)
    (hP5small : P 5 ≤ 9)
    (hPlo5 : carry P 5 = 0) (hPb5 : backCarry P K 5 = 1)
    (hQ4 : Q 4 = 9) (hQlo5 : carry Q 5 = 1)
    (hQb4 : backCarry Q K 4 = 1) (hQb5 : backCarry Q K 5 = 1)
    (hZlo5 : carry Z 5 = 1) (hZb5 : backCarry Z (K + 1) 5 = 0)
    (hYb5 : backCarry Y (K + 1) 5 = 1) : False := by
  have p5 := ports P K 5 hRows.p_admissible (by omega)
  have pq5 := ng P Q K 5 hRows.p_admissible hRows.p_nongrowth
    hRows.pw_columns (by omega)
  simp only [Nat.reduceAdd] at p5 pq5
  have hP5 : P 5 = 9 := by omega
  have hPlo6 : carry P 6 = 0 := by omega
  have hPb6 : backCarry P K 6 = 1 := by omega
  have hQ5 : Q 5 = 9 := by omega
  have q5 := ports Q K 5 hRows.w_admissible (by omega)
  have qz5 := growing Q Z K 5 hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at q5 qz5
  have hQlo6 : carry Q 6 = 1 := by omega
  have hZ5 : Z 5 = 0 := by omega
  have z5 := ports Z (K + 1) 5 hRows.z_admissible (by omega)
  have zy5 := ng Z Y (K + 1) 5 hRows.z_admissible hRows.z_nongrowth
    hRows.zy_columns (by omega)
  have y5 := ports Y (K + 1) 5 hRows.y_admissible (by omega)
  simp only [Nat.reduceAdd] at z5 zy5 y5
  have hZlo6 : carry Z 6 = 0 := by omega
  have hY5small : Y 5 ≤ 2 := by omega
  omega

/-- The first forward-carry reset after the supplied source cut at 3
is exactly there whenever j<m. The output retains both reflected
orientations and the complete low-emission equation. -/
theorem first_source_reset_at_three
    (S P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hSlow : carry S 3 = 1) (hSback : backCarry S K 3 = 0)
    (hPback : backCarry P K 3 = 0)
    (hQprev : Q 2 = 0) (hQlow : carry Q 3 = 0)
    (hQback : backCarry Q K 2 = 0)
    (hZlow : carry Z 3 = 1) (hZback : backCarry Z (K + 1) 3 = 0)
    (hYlow : carry Y 3 = 0) (hYback : backCarry Y (K + 1) 3 = 1)
    (hj : 3 ≤ j) (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAj : A j ≤ 8) (hjm : j < m) :
    S 3 ≤ 4 ∧ carry S 4 = 0 ∧
      P 3 = 2 * S 3 + 1 + backCarry S K 4 ∧
      backCarry S K 4 ≤ 1 ∧
      (S 3 = 4 → backCarry S K 4 = 0) := by
  have hmK := hFirst.valid
  have hhalf := hFirst.half
  have h3m : 3 < m := by omega
  have hP3small := hFirst.before 3 h3m
  have hPlo3 := hFirst.low_carries 3 (by omega)
  have hStep3 := one_zero_preimage_low_step S P K 3 hS hSng
    (by omega) (hSP 3 (by omega)) hSlow hSback hP3small
  have ix3 : K - 1 - 3 = K - 4 := by omega
  simp only [Nat.reduceAdd, ix3] at hStep3
  rcases hStep3 with hPause | hReset
  · rcases hPause with ⟨_hS3, hP3, hSlo4, hSb4⟩
    obtain ⟨hPlo4, hPb4, hQ3, hQlo4, hQb3, hZlo4, hZb4,
      hYlo4, hYb4, hA3⟩ :=
      pause_column_three P Q Z Y A K hRows (by omega) hP3 hPlo3
        hPback hQprev hQlow hQback hZlow hZback hYlow hYback
    have hj4 : 4 ≤ j := by
      by_cases heq : j = 3
      · rw [heq] at hAj
        omega
      · omega
    have h4m : 4 < m := by omega
    have hP4small := hFirst.before 4 h4m
    have hA4small : A 4 ≤ 9 := by
      by_cases heq : j = 4
      · simpa only [heq] using Nat.le_trans hAj (by decide : 8 ≤ 9)
      · have hA4 := hBand 4 (by decide) (by omega)
        omega
    have hStep4 := one_zero_preimage_low_step S P K 4 hS hSng
      (by omega) (hSP 4 (by omega)) hSlo4 hSb4 hP4small
    have ix4 : K - 1 - 4 = K - 5 := by omega
    simp only [Nat.reduceAdd, ix4] at hStep4
    have hP4positive : 1 ≤ P 4 := by
      rcases hStep4 with h9 | h0
      · have hP49 := h9.2.1
        omega
      · have hEmit := h0.2.2.1
        omega
    clear hStep4
    obtain ⟨hPlo5, hPb5, hQ4, hQlo5, hQb4, hQb5, hZlo5, hZb5,
      hYb5, hA4⟩ :=
      pause_column_four P Q Z Y A K hRows (by omega)
        hP4small hP4positive hA4small hPlo4 hPb4 hQ3 hQlo4 hQb3
        hZlo4 hZb4 hYlo4 hYb4
    have hj5 : 5 ≤ j := by
      by_cases heq : j = 4
      · rw [heq] at hAj
        omega
      · omega
    have h5m : 5 < m := by omega
    have hP5small := hFirst.before 5 h5m
    exact False.elim (pause_column_five_impossible P Q Z Y A K hRows
      (by omega) hP5small hPlo5 hPb5 hQ4 hQlo5 hQb4 hQb5
      hZlo5 hZb5 hYb5)
  · have cb := carry_bounded S K hS.2.2.1
    exact ⟨hReset.1, hReset.2.1, hReset.2.2.1,
      cb (K - 4) (by omega), hReset.2.2.2⟩

#print axioms EarlierBandEquation
#print axioms earlier_band_equation
#print axioms first_source_reset_at_three

end Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
