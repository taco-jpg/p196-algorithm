import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore

/-!
The live nongrowing1/10 ancestry is coupled forward to the retained
3/4/10/9 source. No additional older orbit row or following-band premise
is used. The apparent free third coefficient is forced by the actual
reflected carries, then contradicts the final growing column2.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourOneTenAncestryCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore

set_option autoImplicit false
set_option Elab.async false

/- Literal Foundation-notation transports from the existing f529 source. -/
private theorem cell
    (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q i ≤ 1 ∧ carry q (i + 1) ≤ 1 ∧
    backCarry q N i ≤ 1 ∧ backCarry q N (i + 1) ≤ 1 ∧
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    backCarry q N i = (q i + backCarry q N (i + 1)) / 10 := by
  have cb := carry_bounded q N hq.2.2.1
  have ht := folded_carry_transition q N i hi hq.2.2.2.1
  have ix : N - 1 - i = N - (i + 1) := by omega
  refine ⟨cb i (by omega), cb (i + 1) (by omega),
    cb (N - i) (by omega), cb (N - (i + 1)) (by omega), ht.1, ?_⟩
  simpa only [backCarry, ix] using ht.2

private theorem no_grow
    (q p : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hng : carry q N = 0)
    (hMap : ∀ s, s < N → nextColumns q N s = p s)
    (hi : i < N) :
    p i + 10 * (carry q (i + 1) + backCarry q N i) =
      2 * q i + carry q i + backCarry q N (i + 1) := by
  have h := next_column_no_overflow q N i hi hq.2.2.2.1 hng
  rw [hMap i hi] at h
  have ix : N - 1 - i = N - (i + 1) := by omega
  simpa only [backCarry, ix] using h

private theorem grows
    (q p : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hMap : ∀ s, s < N + 1 → nextColumns q N s = p s)
    (hi0 : 0 < i) (hi : i < N) :
    p i + 10 * (carry q (i + 1) + backCarry q N (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q N i := by
  have h := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  rw [hMap i (by omega)] at h
  have ix : N - (i - 1) = N - i + 1 := by omega
  simpa only [backCarry, ix] using h


/-- A genuine1/10 image forces its source to grow with prefix10/18.
The third image coefficient is at least8; no reflected bit at cut2 or3
is selected as an additional premise. -/
theorem one_ten_image_source_lower
    (X R : Nat → Nat) (L D : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hD4 : 4 ≤ D) (h0 : R 0 = 1) (h1 : R 1 = 10) :
    carry X L = 1 ∧ L + 1 = D ∧ X 0 = 10 ∧ X 1 = 18 ∧
      carry X 1 = 1 ∧ carry X 2 = 1 ∧ backCarry X L 1 = 1 ∧
      8 ≤ R 2 := by
  have modeBound : carry X L ≤ 1 :=
    carry_bounded X L hX.2.2.1 L (by omega)
  have positive : 0 < X 0 := hX.2.1
  have c0 : carry X 0 = 0 := rfl
  have hGrow : carry X L = 1 := by
    by_cases hNG : carry X L = 0
    · have hDL : D = L := by
        simpa only [nextWidth, hNG, if_true] using hD.symm
      have mapX : ∀ i, i < L → nextColumns X L i = R i := by
        intro i hi
        exact hXR i (by omega)
      have b0 : backCarry X L 0 = 0 := by
        exact hNG
      rcases cell X L 0 hX hX.1 with
        ⟨_c0b, c1b, _b0b, b1b, ec0, eb0⟩
      change carry X 1 = (X 0 + carry X 0) / 10 at ec0
      change backCarry X L 0 = (X 0 + backCarry X L 1) / 10 at eb0
      have e0 := no_grow X R L 0 hX hNG mapX hX.1
      change R 0 + 10 * (carry X 1 + backCarry X L 0) =
        2 * X 0 + carry X 0 + backCarry X L 1 at e0
      omega
    · omega
  have hDL : D = L + 1 := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hD.symm
  have mapX : ∀ i, i < L + 1 → nextColumns X L i = R i := by
    intro i hi
    exact hXR i (by omega)
  have b0 : backCarry X L 0 = 1 := by
    exact hGrow
  rcases cell X L 0 hX (by omega) with
    ⟨_c0b, c1b, _b0b, b1b, ec0, _eb0⟩
  change carry X 1 = (X 0 + carry X 0) / 10 at ec0
  have e0 := next_column_overflow_outer X L hX.1 hGrow
  rw [hXR 0 (by omega)] at e0
  have x0 : X 0 = 10 := by omega
  have c1 : carry X 1 = 1 := by omega
  rcases cell X L 1 hX (by omega) with
    ⟨_c1b, c2b, _b1b, b2b, ec1, eb1⟩
  change backCarry X L 2 ≤ 1 at b2b
  change carry X 2 = (X 1 + carry X 1) / 10 at ec1
  change backCarry X L 1 = (X 1 + backCarry X L 2) / 10 at eb1
  have e1 := grows X R L 1 hX hGrow mapX (by decide) (by omega)
  change R 1 + 10 * (carry X 2 + backCarry X L 0) =
    X 1 + X 0 + carry X 1 + backCarry X L 1 at e1
  have x1 : X 1 = 18 := by omega
  have c2 : carry X 2 = 1 := by omega
  have b1 : backCarry X L 1 = 1 := by omega
  rcases cell X L 2 hX (by omega) with
    ⟨_c2b, c3b, _b2b, _b3b, ec2, _eb2⟩
  change carry X 3 ≤ 1 at c3b
  change carry X 3 = (X 2 + carry X 2) / 10 at ec2
  have e2 := grows X R L 2 hX hGrow mapX (by decide) (by omega)
  change R 2 + 10 * (carry X 3 + backCarry X L 1) =
    X 2 + X 1 + carry X 2 + backCarry X L 2 at e2
  have hCases : carry X 3 = 0 ∨ carry X 3 = 1 := by omega
  have lower : 8 ≤ R 2 := by
    rcases hCases with zero | one
    · omega
    · omega
  exact ⟨hGrow, hDL.symm, x0, x1, c1, c2, b1, lower⟩


/- Private extraction of the existing proof. Each block has the same true rows,
carry widths, and local equations; the public hypotheses remain unchanged. -/
private theorem fixed_nine_initial_rows
    (X R T q r S : Nat → Nat) (L D M N H K : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hN : nextWidth T M = N)
    (hTQ : ∀ i, i < N → nextColumns T M i = q i)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK9 : 9 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9)
    (hT1 : T 1 = 0) :
    Admissible D R ∧ Admissible M T ∧ Admissible N q ∧ Admissible H r ∧
    D = M ∧ M = N ∧ N = H ∧ H + 1 = K ∧
    carry R D = 0 ∧ carry T M = 0 ∧ carry q N = 0 ∧ carry r H = 1 ∧
    carry R 2 = 1 ∧ backCarry R D 2 = 0 ∧ 8 ≤ R 2 ∧
    T 0 = 3 ∧ q 0 = 6 ∧
    (q 1 = 0 ∨ (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4))) := by
  have computedR := NormalizationBridge.admissible_next X L hX
  rw [hD] at computedR
  have hR : Admissible D R :=
    NormalizationBridge.admissible_congr D (nextColumns X L) R computedR hXR
  have computedT := NormalizationBridge.admissible_next R D hR
  rw [hM] at computedT
  have hT : Admissible M T :=
    NormalizationBridge.admissible_congr M (nextColumns R D) T computedT hRT
  have computedQ := NormalizationBridge.admissible_next T M hT
  rw [hN] at computedQ
  have hq : Admissible N q :=
    NormalizationBridge.admissible_congr N (nextColumns T M) q computedQ hTQ
  have computedr := NormalizationBridge.admissible_next q N hq
  rw [hH] at computedr
  have hr : Admissible H r :=
    NormalizationBridge.admissible_congr H (nextColumns q N) r computedr hQR
  have hSourcePrefix := three_step_fixed_nine_source_restriction
    T q r S M N H K hT hN hTQ hH hQR hK hRS hK9 h0 h1 h2 h3
  rcases hSourcePrefix with ⟨hMN, hNH, hHK, tNG, qNG, rGrow, t0, _tEither, q0, qShape⟩
  have fork := two_step_outer_three_zero_two_fork
    X R T L D M hX hD hXR hM hRT (by omega) t0 (Or.inl hT1)
  have rPorts :
      carry R D = 0 ∧ D = M ∧ R 0 = 1 ∧ R 1 = 10 ∧
      carry R 1 = 0 ∧ backCarry R D 1 = 1 ∧
      carry R 2 = 1 ∧ backCarry R D 2 = 0 ∧ T 1 = 0 := by
    rcases fork with hGood | hBad
    · exact hGood
    · rcases hBad with ⟨_mode, _width, _outer, _second, _low1, _low2,
        _back1, _back2, tTwo⟩
      omega
  rcases rPorts with ⟨rNG, hDM, R0, R1, _cR1, _bR1, cR2, bR2, _tOne⟩
  rcases one_ten_image_source_lower X R L D hX hD hXR
      (by omega) R0 R1 with
    ⟨_xGrow, _hLD, _x0, _x1, _cx1, _cx2, _bx1, R2lower⟩
  exact ⟨hR, hT, hq, hr, hDM, hMN, hNH, hHK,
    rNG, tNG, qNG, rGrow, cR2, bR2, R2lower, t0, q0, qShape⟩

private theorem fixed_nine_middle_columns
    (R T q : Nat → Nat) (D M : Nat)
    (hR : Admissible D R) (hT : Admissible M T)
    (hDM : D = M) (hD4 : 4 ≤ D)
    (rNG : carry R D = 0) (tNG : carry T M = 0)
    (mapR : ∀ i, i < D → nextColumns R D i = T i)
    (mapT : ∀ i, i < M → nextColumns T M i = q i)
    (R2lower : 8 ≤ R 2) (cR2 : carry R 2 = 1)
    (bR2 : backCarry R D 2 = 0)
    (t0 : T 0 = 3) (hT1 : T 1 = 0) (q0 : q 0 = 6)
    (qShape : q 1 = 0 ∨ (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4))) :
    q 1 = 0 ∧ q 2 = 18 := by
  rcases cell R D 2 hR (by omega) with
    ⟨_cR2b, cR3b, _bR2b, bR3b, ecR2, ebR2⟩
  change carry R 3 = (R 2 + carry R 2) / 10 at ecR2
  change backCarry R D 2 = (R 2 + backCarry R D 3) / 10 at ebR2
  have R2upper : R 2 ≤ 9 := by omega
  have cT0 : carry T 0 = 0 := rfl
  have bT0 : backCarry T M 0 = 0 := by
    exact tNG
  rcases cell T M 0 hT (by omega) with
    ⟨_cT0b, cT1b, _bT0b, bT1b, ecT0, _ebT0⟩
  change carry T 1 = (T 0 + carry T 0) / 10 at ecT0
  have eT0 := no_grow T q M 0 hT tNG mapT (by omega)
  change q 0 + 10 * (carry T 1 + backCarry T M 0) =
    2 * T 0 + carry T 0 + backCarry T M 1 at eT0
  have cT1 : carry T 1 = 0 := by omega
  have bT1 : backCarry T M 1 = 0 := by omega
  rcases cell T M 1 hT (by omega) with
    ⟨_cT1b, cT2b, _bT1b, bT2b, ecT1, _ebT1⟩
  change backCarry T M 2 ≤ 1 at bT2b
  change carry T 2 = (T 1 + carry T 1) / 10 at ecT1
  have cT2 : carry T 2 = 0 := by omega
  have eT1 := no_grow T q M 1 hT tNG mapT (by omega)
  change q 1 + 10 * (carry T 2 + backCarry T M 1) =
    2 * T 1 + carry T 1 + backCarry T M 2 at eT1
  have q1 : q 1 = 0 := by
    rcases qShape with zero | five
    · exact zero
    · have hFive : q 1 = 5 := five.1
      omega
  have bT2 : backCarry T M 2 = 0 := by omega
  rcases cell T M 2 hT (by omega) with
    ⟨_cT2b, cT3b, _bT2b, bT3b, ecT2, ebT2⟩
  change carry T 3 = (T 2 + carry T 2) / 10 at ecT2
  change backCarry T M 2 = (T 2 + backCarry T M 3) / 10 at ebT2
  have T2upper : T 2 ≤ 9 := by omega
  have eR2 := no_grow R T D 2 hR rNG mapR (by omega)
  change T 2 + 10 * (carry R 3 + backCarry R D 2) =
    2 * R 2 + carry R 2 + backCarry R D 3 at eR2
  have R2nine : R 2 = 9 := by omega
  have cR3 : carry R 3 = 1 := by omega
  have bR3 : backCarry R D 3 = 0 := by omega
  have T2nine : T 2 = 9 := by omega
  have cT3 : carry T 3 = 0 := by omega
  have bT3 : backCarry T M 3 = 0 := by omega
  have eT2 := no_grow T q M 2 hT tNG mapT (by omega)
  change q 2 + 10 * (carry T 3 + backCarry T M 2) =
    2 * T 2 + carry T 2 + backCarry T M 3 at eT2
  have q2 : q 2 = 18 := by omega
  exact ⟨q1, q2⟩

private theorem fixed_nine_frontier_ports
    (q r S : Nat → Nat) (N H : Nat)
    (hq : Admissible N q) (hr : Admissible H r)
    (hNH : N = H) (hH3 : 3 ≤ H)
    (qNG : carry q N = 0) (rGrow : carry r H = 1)
    (mapQ : ∀ i, i < N → nextColumns q N i = r i)
    (mapr : ∀ i, i < H + 1 → nextColumns r H i = S i)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (q0 : q 0 = 6) (q1 : q 1 = 0) :
    carry q 2 = 0 ∧ backCarry q N 2 = 1 ∧ r 1 = 1 ∧
    carry r 2 = 0 ∧ backCarry r H 1 = 0 := by
  have cr0 : carry r 0 = 0 := rfl
  have br0 : backCarry r H 0 = 1 := by
    exact rGrow
  rcases cell r H 0 hr (by omega) with
    ⟨_cr0b, cr1b, _br0b, br1b, ecr0, ebr0⟩
  change backCarry r H 1 ≤ 1 at br1b
  change carry r 1 = (r 0 + carry r 0) / 10 at ecr0
  change backCarry r H 0 = (r 0 + backCarry r H 1) / 10 at ebr0
  have er0 := next_column_overflow_outer r H hr.1 rGrow
  rw [mapr 0 (by omega)] at er0
  have r0 : r 0 = 12 := by omega
  have cr1 : carry r 1 = 1 := by omega
  have cq0 : carry q 0 = 0 := rfl
  have bq0 : backCarry q N 0 = 0 := by
    exact qNG
  rcases cell q N 0 hq (by omega) with
    ⟨_cq0b, cq1b, _bq0b, bq1b, ecq0, _ebq0⟩
  change carry q 1 = (q 0 + carry q 0) / 10 at ecq0
  have eq0 := no_grow q r N 0 hq qNG mapQ (by omega)
  change r 0 + 10 * (carry q 1 + backCarry q N 0) =
    2 * q 0 + carry q 0 + backCarry q N 1 at eq0
  have cq1 : carry q 1 = 0 := by omega
  have bq1 : backCarry q N 1 = 0 := by omega
  rcases cell q N 1 hq (by omega) with
    ⟨_cq1b, cq2b, _bq1b, bq2b, ecq1, _ebq1⟩
  change backCarry q N 2 ≤ 1 at bq2b
  change carry q 2 = (q 1 + carry q 1) / 10 at ecq1
  have cq2 : carry q 2 = 0 := by omega
  have eq1 := no_grow q r N 1 hq qNG mapQ (by omega)
  change r 1 + 10 * (carry q 2 + backCarry q N 1) =
    2 * q 1 + carry q 1 + backCarry q N 2 at eq1
  have r1Bound : r 1 ≤ 1 := by omega
  rcases cell r H 1 hr (by omega) with
    ⟨_cr1b, cr2b, _br1b, br2b, ecr1, ebr1⟩
  change backCarry r H 2 ≤ 1 at br2b
  change carry r 2 = (r 1 + carry r 1) / 10 at ecr1
  change backCarry r H 1 = (r 1 + backCarry r H 2) / 10 at ebr1
  have cr2 : carry r 2 = 0 := by omega
  have br1 : backCarry r H 1 = 0 := by omega
  have er1 := grows r S H 1 hr rGrow mapr (by decide) (by omega)
  change S 1 + 10 * (carry r 2 + backCarry r H 0) =
    r 1 + r 0 + carry r 1 + backCarry r H 1 at er1
  have r1 : r 1 = 1 := by omega
  have bq2 : backCarry q N 2 = 1 := by omega
  exact ⟨cq2, bq2, r1, cr2, br1⟩

private theorem fixed_nine_final_column
    (q r S : Nat → Nat) (N H : Nat)
    (hq : Admissible N q) (hr : Admissible H r)
    (hNH : N = H) (hH3 : 3 ≤ H)
    (qNG : carry q N = 0) (rGrow : carry r H = 1)
    (mapQ : ∀ i, i < N → nextColumns q N i = r i)
    (mapr : ∀ i, i < H + 1 → nextColumns r H i = S i)
    (h2 : S 2 = 10) (q2 : q 2 = 18)
    (cq2 : carry q 2 = 0) (bq2 : backCarry q N 2 = 1)
    (r1 : r 1 = 1) (cr2 : carry r 2 = 0)
    (br1 : backCarry r H 1 = 0) :
    False := by
  rcases cell q N 2 hq (by omega) with
    ⟨_cq2b, cq3b, _bq2b, bq3b, ecq2, _ebq2⟩
  change backCarry q N 3 ≤ 1 at bq3b
  change carry q 3 = (q 2 + carry q 2) / 10 at ecq2
  have cq3 : carry q 3 = 1 := by omega
  have eq2 := no_grow q r N 2 hq qNG mapQ (by omega)
  change r 2 + 10 * (carry q 3 + backCarry q N 2) =
    2 * q 2 + carry q 2 + backCarry q N 3 at eq2
  have r2lower : 16 ≤ r 2 := by omega
  have r2upper : r 2 ≤ 17 := by omega
  rcases cell r H 2 hr (by omega) with
    ⟨_cr2b, cr3b, _br2b, br3b, ecr2, ebr2⟩
  change carry r 3 = (r 2 + carry r 2) / 10 at ecr2
  change backCarry r H 2 = (r 2 + backCarry r H 3) / 10 at ebr2
  have cr3 : carry r 3 = 1 := by omega
  have br2 : backCarry r H 2 = 1 := by omega
  have er2 := grows r S H 2 hr rGrow mapr (by decide) (by omega)
  change S 2 + 10 * (carry r 3 + backCarry r H 1) =
    r 2 + r 1 + carry r 2 + backCarry r H 2 at er2
  omega

/-- Five genuine edges with the retained final3/4/10/9 prefix cannot
have the earlier outer3 row's second coefficient zero. The actual
reflected carry at R's cut2, inherited from the existing fork, is used;
there is no additional bit, width, or orbit-history premise. -/
theorem five_step_fixed_nine_zero_impossible
    (X R T q r S : Nat → Nat) (L D M N H K : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hN : nextWidth T M = N)
    (hTQ : ∀ i, i < N → nextColumns T M i = q i)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK9 : 9 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9)
    (hT1 : T 1 = 0) :
    False := by
  obtain ⟨hR, hT, hq, hr, hDM, hMN, hNH, hHK,
    rNG, tNG, qNG, rGrow, cR2, bR2, R2lower, t0, q0, qShape⟩ :=
    fixed_nine_initial_rows X R T q r S L D M N H K
      hX hD hXR hM hRT hN hTQ hH hQR hK hRS hK9 h0 h1 h2 h3 hT1
  have mapR : ∀ i, i < D → nextColumns R D i = T i := by
    intro i hi
    exact hRT i (by omega)
  have mapT : ∀ i, i < M → nextColumns T M i = q i := by
    intro i hi
    exact hTQ i (by omega)
  have mapQ : ∀ i, i < N → nextColumns q N i = r i := by
    intro i hi
    exact hQR i (by omega)
  have mapr : ∀ i, i < H + 1 → nextColumns r H i = S i := by
    intro i hi
    exact hRS i (by omega)
  obtain ⟨q1, q2⟩ := fixed_nine_middle_columns R T q D M hR hT hDM
    (by omega) rNG tNG mapR mapT R2lower cR2 bR2 t0 hT1 q0 qShape
  obtain ⟨cq2, bq2, r1, cr2, br1⟩ := fixed_nine_frontier_ports q r S N H hq hr
    hNH (by omega) qNG rGrow mapQ mapr h0 h1 q0 q1
  exact fixed_nine_final_column q r S N H hq hr hNH (by omega)
    qNG rGrow mapQ mapr h2 q2 cq2 bq2 r1 cr2 br1

#print axioms one_ten_image_source_lower
#print axioms five_step_fixed_nine_zero_impossible

end Direct196Nongrowth.KFourUnitFourOneTenAncestryCore
