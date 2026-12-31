import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore

/-!
A reusable obstruction to five genuine image edges ending in an
outer3/second2 row of width at least5. The apparent backward prefix
return to3/2 has third coefficient at most7, but two genuine incoming
edges require that coefficient to be at least9.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore

set_option autoImplicit false
set_option Elab.async false

/- Literal notation adapters from the existing EarlierStepCore. They
only transport the Foundation equations; no ancestry proof is copied. -/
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


/-- Two genuine incoming edges force the third coefficient of a3/2
row to be at least9. The source reflected cut2 is kept physical. -/
theorem two_step_three_two_third_lower
    (X R T : Nat → Nat) (L D M : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hM4 : 4 ≤ M) (h0 : T 0 = 3) (h1 : T 1 = 2) :
    9 ≤ T 2 := by
  have computed := NormalizationBridge.admissible_next X L hX
  rw [hD] at computed
  have hR : Admissible D R :=
    NormalizationBridge.admissible_congr D (nextColumns X L) R computed hXR
  have fork := two_step_outer_three_zero_two_fork
    X R T L D M hX hD hXR hM hRT (by omega) h0 (Or.inr h1)
  rcases fork with hNG | hGrow
  · rcases hNG with ⟨_hng, _hDM, _r0, _r1, _c1, _b1, _c2, _b2, t1⟩
    omega
  · rcases hGrow with ⟨hg, hDM, _r0, r1, _c1, c2, b1, b2, _t1⟩
    have mapR : ∀ i, i < D + 1 → nextColumns R D i = T i := by
      intro i hi
      exact hRT i (by omega)
    rcases cell R D 2 hR (by omega) with
      ⟨_c2b, c3b, _b2b, _b3b, ec2, eb2⟩
    change carry R 3 = (R 2 + carry R 2) / 10 at ec2
    change backCarry R D 2 = (R 2 + backCarry R D 3) / 10 at eb2
    have e2 := grows R T D 2 hR hg mapR (by decide) (by omega)
    change T 2 + 10 * (carry R 3 + backCarry R D 1) =
      R 2 + R 1 + carry R 2 + backCarry R D 2 at e2
    have hCases : carry R 3 = 0 ∨ carry R 3 = 1 := by omega
    rcases hCases with zero | one
    · omega
    · omega

/- The following proof blocks retain the original backward-return
equations, with each source edge elaborated in its own declaration. -/
private theorem backward_twelve_nine_first_edge
    (X R : Nat → Nat) (B C : Nat)
    (hX : Admissible B X)
    (hC : nextWidth X B = C)
    (hXR : ∀ i, i < C → nextColumns X B i = R i)
    (hC4 : 4 ≤ C) (h0 : R 0 = 12) (h1 : R 1 = 9)
    (hBack : backCarry R C 2 = 0) :
    B = C ∧ carry X B = 0 ∧
      X 0 = 6 ∧ X 1 = 4 ∧ X 2 ≤ 14 ∧
      carry X 2 = 0 ∧ backCarry X B 2 = 1 := by
  have computedR := NormalizationBridge.admissible_next X B hX
  rw [hC] at computedR
  have hR : Admissible C R :=
    NormalizationBridge.admissible_congr C (nextColumns X B) R computedR hXR
  have rCell := (cell R C 2 hR (by omega)).2.2.2.2.2
  change backCarry R C 2 = (R 2 + backCarry R C 3) / 10 at rCell
  have r2 : R 2 ≤ 9 := by omega
  have xBound : carry X B ≤ 1 :=
    carry_bounded X B hX.2.2.1 B (by omega)
  have xNG : carry X B = 0 := by
    by_cases zero : carry X B = 0
    · exact zero
    · have hg : carry X B = 1 := by omega
      have e0 := next_column_overflow_outer X B hX.1 hg
      rw [hXR 0 (by omega)] at e0
      have low := column_equation X 0
      change output X 0 + 10 * carry X 1 = X 0 + carry X 0 at low
      have out := output_bounded X 0
      have c0 : carry X 0 = 0 := rfl
      omega
  have hCB : C = B := by
    simpa only [nextWidth, xNG, if_true] using hC.symm
  have mapX : ∀ i, i < B → nextColumns X B i = R i := by
    intro i hi
    exact hXR i (by omega)
  have xL0 : carry X 0 = 0 := rfl
  have xB0 : backCarry X B 0 = 0 := by
    exact xNG
  rcases cell X B 0 hX (by omega) with
    ⟨_xc0b, xc1b, _xb0b, xb1b, xec0, xeb0⟩
  change carry X 1 ≤ 1 at xc1b
  change backCarry X B 1 ≤ 1 at xb1b
  change carry X 1 = (X 0 + carry X 0) / 10 at xec0
  change backCarry X B 0 = (X 0 + backCarry X B 1) / 10 at xeb0
  have xe0 := no_grow X R B 0 hX xNG mapX (by omega)
  change R 0 + 10 * (carry X 1 + backCarry X B 0) =
    2 * X 0 + carry X 0 + backCarry X B 1 at xe0
  have x0 : X 0 = 6 := by omega
  have xL1 : carry X 1 = 0 := by omega
  have xB1 : backCarry X B 1 = 0 := by omega
  rcases cell X B 1 hX (by omega) with
    ⟨_xc1b, xc2b, _xb1b, xb2b, xec1, xeb1⟩
  change carry X 2 ≤ 1 at xc2b
  change backCarry X B 2 ≤ 1 at xb2b
  change carry X 2 = (X 1 + carry X 1) / 10 at xec1
  change backCarry X B 1 = (X 1 + backCarry X B 2) / 10 at xeb1
  have xe1 := no_grow X R B 1 hX xNG mapX (by omega)
  change R 1 + 10 * (carry X 2 + backCarry X B 1) =
    2 * X 1 + carry X 1 + backCarry X B 2 at xe1
  have x1 : X 1 = 4 := by omega
  have xL2 : carry X 2 = 0 := by omega
  have xB2 : backCarry X B 2 = 1 := by omega
  have xc3b : carry X 3 ≤ 1 :=
    carry_bounded X B hX.2.2.1 3 (by omega)
  have xe2 := no_grow X R B 2 hX xNG mapX (by omega)
  change R 2 + 10 * (carry X 3 + backCarry X B 2) =
    2 * X 2 + carry X 2 + backCarry X B 3 at xe2
  have x2 : X 2 ≤ 14 := by omega
  exact ⟨hCB.symm, xNG, x0, x1, x2, xL2, xB2⟩

private theorem backward_six_four_nongrowing
    (Y X : Nat → Nat) (A B : Nat)
    (hY : Admissible A Y)
    (hB : nextWidth Y A = B)
    (hYX : ∀ i, i < B → nextColumns Y A i = X i)
    (hB4 : 4 ≤ B) (x0 : X 0 = 6) (x1 : X 1 = 4) :
    carry Y A = 0 := by
  have yBound : carry Y A ≤ 1 :=
    carry_bounded Y A hY.2.2.1 A (by omega)
  have yL0 : carry Y 0 = 0 := rfl
  have yNG : carry Y A = 0 := by
    by_cases zero : carry Y A = 0
    · exact zero
    · have hg : carry Y A = 1 := by omega
      have hBA : B = A + 1 := by
        simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hB.symm
      have mapY : ∀ i, i < A + 1 → nextColumns Y A i = X i := by
        intro i hi
        exact hYX i (by omega)
      have yB0 : backCarry Y A 0 = 1 := by
        exact hg
      rcases cell Y A 0 hY (by omega) with
        ⟨_yc0b, yc1b, _yb0b, yb1b, yec0, yeb0⟩
      change carry Y 1 ≤ 1 at yc1b
      change backCarry Y A 1 ≤ 1 at yb1b
      change carry Y 1 = (Y 0 + carry Y 0) / 10 at yec0
      change backCarry Y A 0 = (Y 0 + backCarry Y A 1) / 10 at yeb0
      have ye0 := next_column_overflow_outer Y A hY.1 hg
      rw [hYX 0 (by omega)] at ye0
      have y0 : Y 0 = 15 := by omega
      have yL1 : carry Y 1 = 1 := by omega
      rcases cell Y A 1 hY (by omega) with
        ⟨_yc1b, yc2b, _yb1b, _yb2b, yec1, _yeb1⟩
      change carry Y 2 = (Y 1 + carry Y 1) / 10 at yec1
      have ye1 := grows Y X A 1 hY hg mapY (by decide) (by omega)
      change X 1 + 10 * (carry Y 2 + backCarry Y A 0) =
        Y 1 + Y 0 + carry Y 1 + backCarry Y A 1 at ye1
      omega
  exact yNG

private theorem backward_six_four_prefix
    (Y X : Nat → Nat) (A B : Nat)
    (hY : Admissible A Y)
    (hB : nextWidth Y A = B)
    (hYX : ∀ i, i < B → nextColumns Y A i = X i)
    (hB4 : 4 ≤ B) (x0 : X 0 = 6) (x1 : X 1 = 4)
    (x2 : X 2 ≤ 14) :
    A = B ∧ carry Y A = 0 ∧
      Y 0 = 3 ∧ Y 1 = 2 ∧ Y 2 ≤ 7 ∧
      carry Y 2 = 0 ∧ backCarry Y A 2 = 0 := by
  have yNG := backward_six_four_nongrowing
    Y X A B hY hB hYX hB4 x0 x1
  have yL0 : carry Y 0 = 0 := rfl
  have hBA : B = A := by
    simpa only [nextWidth, yNG, if_true] using hB.symm
  have mapY : ∀ i, i < A → nextColumns Y A i = X i := by
    intro i hi
    exact hYX i (by omega)
  have yB0 : backCarry Y A 0 = 0 := by
    exact yNG
  rcases cell Y A 0 hY (by omega) with
    ⟨_yc0b, yc1b, _yb0b, yb1b, yec0, yeb0⟩
  change carry Y 1 ≤ 1 at yc1b
  change backCarry Y A 1 ≤ 1 at yb1b
  change carry Y 1 = (Y 0 + carry Y 0) / 10 at yec0
  change backCarry Y A 0 = (Y 0 + backCarry Y A 1) / 10 at yeb0
  have ye0 := no_grow Y X A 0 hY yNG mapY (by omega)
  change X 0 + 10 * (carry Y 1 + backCarry Y A 0) =
    2 * Y 0 + carry Y 0 + backCarry Y A 1 at ye0
  have y0 : Y 0 = 3 := by omega
  have yL1 : carry Y 1 = 0 := by omega
  have yB1 : backCarry Y A 1 = 0 := by omega
  rcases cell Y A 1 hY (by omega) with
    ⟨_yc1b, yc2b, _yb1b, yb2b, yec1, yeb1⟩
  change carry Y 2 ≤ 1 at yc2b
  change backCarry Y A 2 ≤ 1 at yb2b
  change carry Y 2 = (Y 1 + carry Y 1) / 10 at yec1
  change backCarry Y A 1 = (Y 1 + backCarry Y A 2) / 10 at yeb1
  have ye1 := no_grow Y X A 1 hY yNG mapY (by omega)
  change X 1 + 10 * (carry Y 2 + backCarry Y A 1) =
    2 * Y 1 + carry Y 1 + backCarry Y A 2 at ye1
  have y1 : Y 1 = 2 := by omega
  have yL2 : carry Y 2 = 0 := by omega
  have yB2 : backCarry Y A 2 = 0 := by omega
  rcases cell Y A 2 hY (by omega) with
    ⟨_yc2b, _yc3b, _yb2b, _yb3b, yec2, yeb2⟩
  change carry Y 3 = (Y 2 + carry Y 2) / 10 at yec2
  change backCarry Y A 2 = (Y 2 + backCarry Y A 3) / 10 at yeb2
  have yL3 : carry Y 3 = 0 := by omega
  have ye2 := no_grow Y X A 2 hY yNG mapY (by omega)
  change X 2 + 10 * (carry Y 3 + backCarry Y A 2) =
    2 * Y 2 + carry Y 2 + backCarry Y A 3 at ye2
  have y2 : Y 2 ≤ 7 := by omega
  exact ⟨hBA.symm, yNG, y0, y1, y2, yL2, yB2⟩

/-- A12/9 row with its genuine reflected cut2 equal to0 returns
backward through two nongrowing edges to a3/2 row whose third
coefficient is at most7. Both widths and both source cuts are returned. -/
theorem two_step_twelve_nine_backward_return
    (Y X R : Nat → Nat) (A B C : Nat)
    (hY : Admissible A Y)
    (hB : nextWidth Y A = B)
    (hYX : ∀ i, i < B → nextColumns Y A i = X i)
    (hC : nextWidth X B = C)
    (hXR : ∀ i, i < C → nextColumns X B i = R i)
    (hC4 : 4 ≤ C) (h0 : R 0 = 12) (h1 : R 1 = 9)
    (hBack : backCarry R C 2 = 0) :
    A = B ∧ B = C ∧ carry Y A = 0 ∧ carry X B = 0 ∧
      Y 0 = 3 ∧ Y 1 = 2 ∧ Y 2 ≤ 7 ∧
      X 0 = 6 ∧ X 1 = 4 ∧ X 2 ≤ 14 ∧
      carry Y 2 = 0 ∧ backCarry Y A 2 = 0 ∧
      carry X 2 = 0 ∧ backCarry X B 2 = 1 := by
  have computedX := NormalizationBridge.admissible_next Y A hY
  rw [hB] at computedX
  have hX : Admissible B X :=
    NormalizationBridge.admissible_congr B (nextColumns Y A) X computedX hYX
  rcases backward_twelve_nine_first_edge
    X R B C hX hC hXR hC4 h0 h1 hBack with
    ⟨hBC, xNG, x0, x1, x2, xL2, xB2⟩
  have hB4 : 4 ≤ B := by omega
  rcases backward_six_four_prefix
    Y X A B hY hB hYX hB4 x0 x1 x2 with
    ⟨hAB, yNG, y0, y1, y2, yL2, yB2⟩
  exact ⟨hAB, hBC, yNG, xNG, y0, y1, y2,
    x0, x1, x2, yL2, yB2, xL2, xB2⟩

/-- Five genuine image edges cannot end at an admissible-width3/2
prefix. The contradiction compares the upper and lower third-coefficient
bounds for the SAME returned Y row, with all five actual maps retained. -/
theorem five_step_three_two_impossible
    (W Z Y X R T : Nat → Nat) (A B C D E F : Nat)
    (hW : Admissible A W)
    (hB : nextWidth W A = B)
    (hWZ : ∀ i, i < B → nextColumns W A i = Z i)
    (hC : nextWidth Z B = C)
    (hZY : ∀ i, i < C → nextColumns Z B i = Y i)
    (hD : nextWidth Y C = D)
    (hYX : ∀ i, i < D → nextColumns Y C i = X i)
    (hE : nextWidth X D = E)
    (hXR : ∀ i, i < E → nextColumns X D i = R i)
    (hF : nextWidth R E = F)
    (hRT : ∀ i, i < F → nextColumns R E i = T i)
    (hF5 : 5 ≤ F) (h0 : T 0 = 3) (h1 : T 1 = 2) : False := by
  have computedZ := NormalizationBridge.admissible_next W A hW
  rw [hB] at computedZ
  have hZ : Admissible B Z :=
    NormalizationBridge.admissible_congr B (nextColumns W A) Z computedZ hWZ
  have computedY := NormalizationBridge.admissible_next Z B hZ
  rw [hC] at computedY
  have hY : Admissible C Y :=
    NormalizationBridge.admissible_congr C (nextColumns Z B) Y computedY hZY
  have computedX := NormalizationBridge.admissible_next Y C hY
  rw [hD] at computedX
  have hX : Admissible D X :=
    NormalizationBridge.admissible_congr D (nextColumns Y C) X computedX hYX
  have fork := two_step_outer_three_zero_two_fork
    X R T D E F hX hE hXR hF hRT (by omega) h0 (Or.inr h1)
  rcases fork with hNG | hGrow
  · rcases hNG with ⟨_hng, _hEF, _r0, _r1, _c1, _b1, _c2, _b2, t1⟩
    omega
  · rcases hGrow with ⟨_hg, hEF, r0, r1, _c1, _c2, _b1, b2, _t1⟩
    have returned := two_step_twelve_nine_backward_return
      Y X R C D E hY hD hYX hE hXR (by omega) r0 r1 b2
    rcases returned with ⟨hCD, hDE, _yNG, _xNG, y0, y1, y2,
      _x0, _x1, _x2, _yL2, _yB2, _xL2, _xB2⟩
    have lower := two_step_three_two_third_lower
      W Z Y A B C hW hB hWZ hC hZY (by omega) y0 y1
    omega

#print axioms two_step_three_two_third_lower
#print axioms two_step_twelve_nine_backward_return
#print axioms five_step_three_two_impossible

end Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore
