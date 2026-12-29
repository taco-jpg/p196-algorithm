import P196.Direct196Nongrowth.KFourGrowingNineHighObstruction
import P196.Direct196Nongrowth.KFourGrowingNineLowObstruction
import P196.Direct196Nongrowth.KFourUnitFourEarlierHighActual
import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
import P196.Direct196Nongrowth.KFourUnitFourMiddleTerminalCore

/-!
SAME zero-third first-high/terminal coupling.
This successor does not alter the original29 caller or any prior source.
SOURCE_ONLY_UNCOMPILED: no Lean invocation has been performed for this file.
The odd-Q/00 orientation is treated conditionally; the other orientations,
short gaps, and the full original196 obligation remain explicit.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore
open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourMiddleTerminalCore

set_option autoImplicit false
set_option Elab.async false

private theorem nine_zero_ports_between
    (q : Nat → Nat) (K a b : Nat) (hq : Admissible K q)
    (hab : a ≤ b) (hbK : b ≤ K)
    (hBand : ∀ i, a ≤ i → i < b → q i = 9)
    (hLow : carry q a = 0) (hBack : carry q (K - a) = 0) :
    ∀ i, a ≤ i → i ≤ b →
      carry q i = 0 ∧ carry q (K - i) = 0 := by
  have hStep : ∀ n, a + n ≤ b →
      carry q (a + n) = 0 ∧ carry q (K - (a + n)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _hn
      simpa only [Nat.add_zero] using And.intro hLow hBack
    | succ n ih =>
      intro hn
      have hPrev := ih (by omega)
      have hi : a + n < K := by omega
      have hNine := hBand (a + n) (by omega) (by omega)
      have hL : carry q (a + n + 1) = 0 := by
        change (q (a + n) + carry q (a + n)) / 10 = 0
        rw [hNine, hPrev.1]
      have hEquation :=
        (folded_carry_transition q K (a + n) hi hq.2.2.2.1).2
      have hBit := carry_bounded q K hq.2.2.1
        (K - 1 - (a + n)) (by omega)
      rw [hNine, hPrev.2] at hEquation
      have hInner : carry q (K - 1 - (a + n)) = 0 := by omega
      have hIndex : K - (a + n + 1) = K - 1 - (a + n) := by omega
      have hB : carry q (K - (a + n + 1)) = 0 := by
        rw [hIndex]
        exact hInner
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using And.intro hL hB
  intro i hai hib
  have hIndex : a + (i - a) = i := by omega
  have h := hStep (i - a) (by omega)
  simpa only [hIndex] using h

private theorem nongrowing_eighteen_center
    (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hNG : carry q L = 0)
    (hMap : ∀ k, k < L → nextColumns q L k = r k)
    (hi0 : 0 < i) (hi1 : i + 1 < L)
    (hPrevious : q (i - 1) = 18) (hCurrent : q i = 18)
    (hNext : q (i + 1) = 18) : r i = 18 := by
  have hBand : EighteenBand q (i - 1) (1 + 2) := by
    intro k hLower hUpper
    have hCases : k = i - 1 ∨ k = i ∨ k = i + 1 := by omega
    rcases hCases with rfl | rfl | rfl
    · exact hPrevious
    · exact hCurrent
    · exact hNext
  have h := nongrowing_eighteen_band q r L (i - 1) 1 hq hNG hMap
    (by omega) hBand
  exact h i (by omega) (by omega)

/-- The original literal final_low field supplies the complete word
constraint used below. This is a projection of the supplied actual record,
not a replacement terminal premise. -/
theorem actual_final_low_context
    (t L W : Nat) (d e g : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g) :
    LowWordContext (columnSum e L) L := by
  have ha := NormalizationBridge.canonical_admissible _ _ _
    hF.full.profiled.run.start
  have hcar := hF.full.profiled.run.literal_carries t L 4 d e
  have h0 : carry (columnSum e L) L = 0 := hcar.1
  have h1 : carry (row1 (columnSum e L) L) L = 0 :=
    hcar.2.1 (by decide)
  have h2 : carry (row2 (columnSum e L) L) L = 0 :=
    hcar.2.2.1 (by decide)
  have hFinal : ∀ i, i < L → row3 (columnSum e L) L i ≤ 9 := by
    intro i hi
    have h := hF.full.profiled.final_low i hi
    have z1 : carry (nextColumns (columnSum e L) L) L = 0 := h1
    simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs,
      nextWidth, h0, z1, if_true, Nat.reduceSub] using h
  exact ⟨ha, h0, h1, h2, hFinal⟩

private theorem actual_rows_from_ports
    (t L W U V : Nat) (d e g b x : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5)
    (hUV : U = V + 1)
    (hGrowth : carry (columnSum x V) V = 1) :
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U := by
  have hNG : carry (columnSum b U) U = 0 := by
    rcases hmodes with hng | hg
    · exact hng.1
    · have hSource := hg.2.1
      omega
  have hUW : U = W := by
    simpa only [nextWidth, hNG, if_true] using hwidth
  subst W
  have hL : U + 1 = L := hF.incoming_width
  subst L
  have hAB := canonical_step_digits
    (orbit 196 (t - 6)) (orbit 196 (t - 5)) V U x b hx hb hXB
  exact {
    incoming_admissible := NormalizationBridge.canonical_admissible _ _ _ hx
    incoming_growing := hGrowth
    width := hUV
    incoming_columns := hAB.columns
    outgoing := {
      source_admissible := NormalizationBridge.canonical_admissible _ _ _ hb
      middle_admissible := NormalizationBridge.canonical_admissible _ _ _ hF.incoming
      source_nongrowing := hNG
      middle_growing := hF.incoming_carry
      source_columns := hcolumns
      middle_columns := hF.incoming_columns
    }
    final_low := actual_final_low_context t (U + 1) U d e g hF
  }

/-- The existing odd-lock theorem is consumed without repeating its
first-high proof. In the actual 00 Q orientation, every sufficiently
interior column of this SAME finite suffix is A18. The endpoints are
explicit and no relation to the old later-high k is assumed. -/
theorem odd_zero_ports_force_eighteen_band
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBefore : j < m) (hOdd : Q j % 2 = 1)
    (hLow : carry Q (j + 1) = 0)
    (hBack : carry Q (K - (j + 1)) = 0) :
    ∀ i, j + 4 ≤ i → i + 2 < m → A i = 18 := by
  have hmK := hFirst.valid
  have hNine : ∀ i, j + 1 ≤ i → i < m → Q i = 9 := by
    intro i hji him
    exact first_high_odd_locks_suffix P Q Z Y A K 3 m j i
      hRows hFirst hBefore hOdd (by omega) him
  have hPorts := nine_zero_ports_between Q K (j + 1) m
    hRows.w_admissible (by omega) (by omega) hNine hLow hBack
  have hZ : ∀ i, j + 2 ≤ i → i < m → Z i = 18 := by
    intro i hji him
    have hi0 : 0 < i := by omega
    have hiK : i < K := by omega
    have hCurrent := hNine i (by omega) him
    have hPrevious := hNine (i - 1) (by omega) (by omega)
    have hLowI := (hPorts i (by omega) (by omega)).1
    have hLowNext := (hPorts (i + 1) (by omega) (by omega)).1
    have hBackI := (hPorts i (by omega) (by omega)).2
    have hBackPrevious := (hPorts (i - 1) (by omega) (by omega)).2
    have hIndex : K - (i - 1) = K - i + 1 := by omega
    rw [hIndex] at hBackPrevious
    have h := next_column_overflow_interior Q K i hi0 hiK
      hRows.w_admissible.2.2.2.1 hRows.w_growth
    rw [hRows.wz_columns i (by omega), hCurrent, hPrevious,
      hLowI, hLowNext, hBackI, hBackPrevious] at h
    omega
  have hY : ∀ i, j + 3 ≤ i → i + 1 < m → Y i = 18 := by
    intro i hji him
    exact nongrowing_eighteen_center Z Y (K + 1) i
      hRows.z_admissible hRows.z_nongrowth hRows.zy_columns
      (by omega) (by omega)
      (hZ (i - 1) (by omega) (by omega))
      (hZ i (by omega) (by omega))
      (hZ (i + 1) (by omega) (by omega))
  intro i hji him
  exact nongrowing_eighteen_center Y A (K + 1) i
    hRows.y_admissible hRows.y_nongrowth hRows.ya_columns
    (by omega) (by omega)
    (hY (i - 1) (by omega) (by omega))
    (hY i (by omega) (by omega))
    (hY (i + 1) (by omega) (by omega))

/-- In the true odd-Q/00 orientation, a gap of at least thirteen columns
would supply seven SAME A18 columns. The original terminal-low supplier
rejects that interval; no order between m and the old later-high k is used. -/
theorem odd_zero_ports_terminal_gap
    (P Q Z Y A B G E : Nat → Nat) (K V U m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hBefore : j < m) (hOdd : Q j % 2 = 1)
    (hLow : carry Q (j + 1) = 0)
    (hBack : carry Q (K - (j + 1)) = 0) : m ≤ j + 12 := by
  by_cases hBound : m ≤ j + 12
  · exact hBound
  · have hLong : j + 13 ≤ m := by omega
    have hmK := hFirst.valid
    have hBand := odd_zero_ports_force_eighteen_band P Q Z Y A K m j
      hRows hFirst hBefore hOdd hLow hBack
    have hNo := no_long_eighteen_band A B G E V U (j + 4) 1 hC
      (by decide) (by omega)
    exact False.elim (hNo (by
      intro i hLower hUpper
      exact hBand i hLower (by omega)))

/-- Exact old existential fields, plus the derived SAME CoupledRows and
conditional odd-Q/00 gap bound. The full third-cell disjunction remains. -/
def OriginalZeroThirdFinalLow (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          (columnSum w K 2 = 0 → j < m →
            columnSum w K j % 2 = 1 →
            carry (columnSum w K) (j + 1) = 0 →
            carry (columnSum w K) (K - (j + 1)) = 0 →
            m ≤ j + 12))

theorem same_supplied_zero_third_final_low
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y := by
  have hOld := same_supplied_earlier_high
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  obtain ⟨w, K, v, J, hKeep, hRows, m, hFirst,
    hLowDigit, hHighDigit, hPair, hPrevious, hGrowing,
    hZeroPosition, hNinePosition, hJK⟩ := hOld.2
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hp.1.1.1 hp.1.1.2.2.1
  have hVK : V = K + 1 := by
    have hRM : R = M := hp.2.1
    have hMV : M = V := hp.1.2.1
    have hRK : R = K + 1 := by
      obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hRest⟩ := hKeep
      rcases hWPrefix with hng | hg
      · have hNoGrowth := hng.2.1
        omega
      · exact hg.1
    omega
  refine ⟨hOld, w, K, v, J, hKeep, hRows, hC, m, hFirst,
    hLowDigit, hHighDigit, hPair, hPrevious, hGrowing,
    hZeroPosition, hNinePosition, ?_⟩
  intro he
  obtain ⟨j, k, hTail, hAlternatives, hNineOrder⟩ := hJK he
  refine ⟨j, k, hTail, hAlternatives, hNineOrder, ?_⟩
  intro _hZero hBefore hOdd hLow hBack
  exact odd_zero_ports_terminal_gap
    (columnSum v J) (columnSum w K) (columnSum z R)
    (columnSum y M) (columnSum x V) (columnSum b U)
    (columnSum g W) (columnSum e L) K V U m j
    hRows hFirst hC hVK hBefore hOdd hLow hBack



/- The following additive refinement uses the exact zero-third incoming
ports at column 3. It does not assert m <= j or settle later departures. -/

private theorem entry_backward (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have ix : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, ix] using h

private theorem entry_ng_balance (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hNG : carry q L = 0)
    (hMap : ∀ k, k < L → nextColumns q L k = r k) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi hq.2.2.2.1 hNG
  have ix : L - (i + 1) = L - 1 - i := by omega
  simpa only [hMap i hi, backCarry, ix] using h

private theorem entry_growing_balance (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hG : carry q L = 1)
    (hMap : ∀ k, k < L + 1 → nextColumns q L k = r k) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hG
  have ix : L - (i - 1) = L - i + 1 := by omega
  simpa only [hMap i (by omega), backCarry, ix] using h

private theorem six_forces_y_thirteen (y l b : Nat)
    (_hy : y ≤ 18) (hb : b ≤ 1)
    (hL : l = y / 10) (hB : 1 = (y + b) / 10)
    (hEq : 6 + 10 * (l + 1) = 2 * y + b) :
    y = 13 ∧ l = 1 ∧ b = 0 := by
  have hy10 : 10 ≤ y := by
    by_contra hNot
    have hy9 : y ≤ 9 := by omega
    have hl0 : l = 0 := by omega
    omega
  have hl1 : l = 1 := by omega
  exact ⟨by omega, hl1, by omega⟩

private theorem thirteen_forces_z_six (z l b : Nat)
    (_hz : z ≤ 18) (hb : b ≤ 1)
    (hL : l = (z + 1) / 10) (hB : 0 = (z + b) / 10)
    (hEq : 13 + 10 * l = 2 * z + 1 + b) :
    z = 6 ∧ l = 0 ∧ b = 0 := by
  have hz9 : z ≤ 9 := by omega
  have hz8 : z ≤ 8 := by
    by_contra hNot
    have hzEq : z = 9 := by omega
    have hl1 : l = 1 := by omega
    omega
  have hl0 : l = 0 := by omega
  exact ⟨by omega, hl0, by omega⟩

private theorem z_six_growing_preimages (q l b r : Nat)
    (hq : q ≤ 18) (_hb : b ≤ 1) (hr : r ≤ 1)
    (hL : l = q / 10) (hB : b = (q + r) / 10)
    (hEq : 6 + 10 * l = q + b) :
    (q = 6 ∧ l = 0 ∧ b = 0) ∨ (q = 15 ∧ l = 1 ∧ b = 1) := by
  by_cases hSmall : q ≤ 9
  · have hl0 : l = 0 := by omega
    have hq8 : q ≤ 8 := by omega
    have hb0 : b = 0 := by omega
    exact Or.inl ⟨by omega, hl0, hb0⟩
  · have hq10 : 10 ≤ q := by omega
    have hl1 : l = 1 := by omega
    have hb1 : b = 1 := by omega
    exact Or.inr ⟨by omega, hl1, hb1⟩

private theorem next_z_small (z y l bz byp : Nat)
    (_hz : z ≤ 18) (_hy : y ≤ 18) (_hbz : bz ≤ 1) (_hby : byp ≤ 1)
    (hL : l = z / 10)
    (hBZ : 0 = (z + bz) / 10) (hBY : 0 = (y + byp) / 10)
    (hEq : y + 10 * l = 2 * z + bz) : z ≤ 4 := by
  have hz9 : z ≤ 9 := by omega
  have hy9 : y ≤ 9 := by omega
  have hl0 : l = 0 := by omega
  omega

private theorem after_q_six_lower (q z l b r : Nat)
    (hq : q ≤ 18) (_hb : b ≤ 1) (hr : r ≤ 1)
    (hL : l = q / 10) (hB : b = (q + r) / 10)
    (hEq : z + 10 * l = q + 6 + b) : 5 ≤ z := by
  by_cases hSmall : q ≤ 9
  · have hl0 : l = 0 := by omega
    omega
  · have hq10 : 10 ≤ q := by omega
    have hl1 : l = 1 := by omega
    have hb1 : b = 1 := by omega
    omega

private theorem after_q_fifteen_lower (q z l b r : Nat)
    (hq : q ≤ 18) (_hb : b ≤ 1) (_hr : r ≤ 1)
    (hL : l = (q + 1) / 10) (_hB : b = (q + r) / 10)
    (hEq : z + 10 * (l + 1) = q + 16 + b) : 5 ≤ z := by
  by_cases hSmall : q ≤ 8
  · have hl0 : l = 0 := by omega
    omega
  · have hq9 : 9 ≤ q := by omega
    have hl1 : l = 1 := by omega
    omega

/-- The complete zero-third entry cannot have A3=6. If it did, the
two SAME NG equations would force Y3=13, Z3=6 and their next reflected
ports zero. The next Z/Y cell then gives Z4<=4, whereas the SAME
growing Q window gives Z4>=5 in both Q3=6 and Q3=15 orientations.
The supplied valid-index bound is derived from the old zero-third
alternative in the actual consumer below. -/
theorem zero_third_entry_ne_six
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hK : 5 ≤ K)
    (hQ2 : Q 2 = 0) (hQLow : carry Q 3 = 0)
    (hQB2 : backCarry Q K 2 = 0)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1) :
    A 3 ≠ 6 := by
  intro hSix
  have y3 := entry_ng_balance Y A (K + 1) 3 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  have yb3 := entry_backward Y (K + 1) 3 hRows.y_admissible (by omega)
  have yl3 : carry Y 4 = (Y 3 + carry Y 3) / 10 := by rfl
  have yb4 := backCarry_bounded Y (K + 1) 4 hRows.y_admissible.2.2.1
  rw [hSix, hYLow, hYBack] at y3
  rw [hYBack] at yb3
  rw [hYLow] at yl3
  obtain ⟨hy13, _hyLow4, hyBack4⟩ :=
    six_forces_y_thirteen (Y 3) (carry Y 4) (backCarry Y (K + 1) 4)
      (hRows.y_admissible.2.2.1 3 (by omega)) yb4
      (by simpa only [Nat.add_zero] using yl3)
      (by simpa only [Nat.reduceAdd] using yb3)
      (by simpa only [Nat.reduceAdd, Nat.add_zero] using y3)
  have z3 := entry_ng_balance Z Y (K + 1) 3 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  have zb3 := entry_backward Z (K + 1) 3 hRows.z_admissible (by omega)
  have zl3 : carry Z 4 = (Z 3 + carry Z 3) / 10 := by rfl
  have zb4 := backCarry_bounded Z (K + 1) 4 hRows.z_admissible.2.2.1
  rw [hy13, hZLow, hZBack] at z3
  rw [hZBack] at zb3
  rw [hZLow] at zl3
  obtain ⟨hz6, hzLow4, hzBack4⟩ :=
    thirteen_forces_z_six (Z 3) (carry Z 4) (backCarry Z (K + 1) 4)
      (hRows.z_admissible.2.2.1 3 (by omega)) zb4 zl3
      (by simpa only [Nat.reduceAdd] using zb3)
      (by simpa only [Nat.reduceAdd, Nat.add_zero] using z3)
  have q3 := entry_growing_balance Q Z K 3 hRows.w_admissible
    (by decide) (by omega) hRows.w_growth hRows.wz_columns
  have qb3 := entry_backward Q K 3 hRows.w_admissible (by omega)
  have ql3 : carry Q 4 = (Q 3 + carry Q 3) / 10 := by rfl
  have qb3b := backCarry_bounded Q K 3 hRows.w_admissible.2.2.1
  have qb4b := backCarry_bounded Q K 4 hRows.w_admissible.2.2.1
  have q3' : 6 + 10 * carry Q 4 = Q 3 + backCarry Q K 3 := by
    simpa only [Nat.reduceSub, Nat.reduceAdd, hz6, hQB2, hQ2,
      hQLow, Nat.add_zero] using q3
  rw [hQLow] at ql3
  have hCases := z_six_growing_preimages (Q 3) (carry Q 4)
    (backCarry Q K 3) (backCarry Q K 4)
    (hRows.w_admissible.2.2.1 3 (by omega)) qb3b qb4b
    (by simpa only [Nat.add_zero] using ql3)
    (by simpa only [Nat.reduceAdd] using qb3) q3'
  have z4 := entry_ng_balance Z Y (K + 1) 4 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  have zb4eq := entry_backward Z (K + 1) 4 hRows.z_admissible (by omega)
  have yb4eq := entry_backward Y (K + 1) 4 hRows.y_admissible (by omega)
  have zl4 : carry Z 5 = (Z 4 + carry Z 4) / 10 := by rfl
  rw [hzLow4, hzBack4] at z4
  rw [hzBack4] at zb4eq
  rw [hyBack4] at yb4eq
  rw [hzLow4] at zl4
  have hz4small := next_z_small (Z 4) (Y 4) (carry Z 5)
    (backCarry Z (K + 1) 5) (backCarry Y (K + 1) 5)
    (hRows.z_admissible.2.2.1 4 (by omega))
    (hRows.y_admissible.2.2.1 4 (by omega))
    (backCarry_bounded Z (K + 1) 5 hRows.z_admissible.2.2.1)
    (backCarry_bounded Y (K + 1) 5 hRows.y_admissible.2.2.1)
    (by simpa only [Nat.add_zero] using zl4)
    (by simpa only [Nat.reduceAdd] using zb4eq)
    (by simpa only [Nat.reduceAdd] using yb4eq)
    (by simpa only [Nat.reduceAdd, Nat.add_zero] using z4)
  have q4 := entry_growing_balance Q Z K 4 hRows.w_admissible
    (by decide) (by omega) hRows.w_growth hRows.wz_columns
  have qb4eq := entry_backward Q K 4 hRows.w_admissible (by omega)
  have ql4 : carry Q 5 = (Q 4 + carry Q 4) / 10 := by rfl
  have hq4 := hRows.w_admissible.2.2.1 4 (by omega)
  have qb5b := backCarry_bounded Q K 5 hRows.w_admissible.2.2.1
  have hz4large : 5 ≤ Z 4 := by
    rcases hCases with ⟨hQ, hL, hB⟩ | ⟨hQ, hL, hB⟩
    · rw [hL] at ql4
      apply after_q_six_lower (Q 4) (Z 4) (carry Q 5)
        (backCarry Q K 4) (backCarry Q K 5) hq4 qb4b qb5b
        (by simpa only [Nat.add_zero] using ql4)
        (by simpa only [Nat.reduceAdd] using qb4eq)
      simpa only [Nat.reduceSub, Nat.reduceAdd, hQ, hL, hB, Nat.add_zero] using q4
    · rw [hL] at ql4
      apply after_q_fifteen_lower (Q 4) (Z 4) (carry Q 5)
        (backCarry Q K 4) (backCarry Q K 5) hq4 qb4b qb5b ql4
        (by simpa only [Nat.reduceAdd] using qb4eq)
      have hq4' := q4
      simp only [Nat.reduceSub, Nat.reduceAdd, hQ, hL, hB] at hq4'
      omega
  omega


/-- The complete preceding actual result is retained first. The added
universal clause refines every SAME retained tuple supplied by that
result; no new existential witness or caller premise is chosen.
In its zero-third arm A3=6 is impossible. If the existing departure is
j=3, its literal emission balance also excludes E3=3 and E3=4.
This does not force j=3, m<=j, or the zero-third alternative. -/
theorem same_supplied_zero_third_initial_six
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4)) := by
  have hOld := same_supplied_zero_third_final_low
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hSelected := hOld.1.1.1.2.selected_old_third
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMK : M = K + 1 := by omega
  obtain ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh, _hY0, _hY1,
    _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩ := hp.1.2
  have hYLow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hNine | hFourteen
    · exact hNine.2.1
    · have hY2 := hSelected.1
      have hY14 := hFourteen.1
      omega
  have hYBack : backCarry (columnSum y M) (K + 1) 3 = 1 := by
    change carry (columnSum y M) (K + 1 - 3) = 1
    rw [← hMK]
    exact hYback
  have hZLow : carry (columnSum z R) 3 = 1 := hSelected.2.2.1
  have hZBack : backCarry (columnSum z R) (K + 1) 3 = 0 := by
    change carry (columnSum z R) (K + 1 - 3) = 0
    rw [← hRK]
    exact hSelected.2.2.2.1
  have hSix : columnSum x V 3 ≠ 6 := by
    rcases hCoupled with hZeroPorts | hNinePorts
    · obtain ⟨hK6, _hQ2, _hP2, _hPLow, _hPBack, _hw2, _hwh2,
        hQLow, hQB2, _hQB3, _hz2, _hzh2⟩ := hZeroPorts
      exact zero_third_entry_ne_six
        (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K hRows (by omega)
        hZero hQLow hQB2 hZLow hZBack hYLow hYBack
    · have hQ9 := hNinePorts.2.1
      omega
  refine ⟨hSix, ?_⟩
  intro j k hTail hj
  subst j
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, _hCut, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, _hIncoming, _hA4, _hA8,
    _hAnext, _hB, hBalance, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    (NormalizationBridge.canonical_admissible _ _ _ hb).2.2.1
  constructor
  · intro hE3
    have hA6 : columnSum x V 3 = 6 := by omega
    exact hSix hA6
  · intro hE4
    have hA6 : columnSum x V 3 = 6 := by omega
    exact hSix hA6


private theorem seven_forces_y_thirteen (y l b : Nat)
    (_hy : y ≤ 18) (hb : b ≤ 1)
    (hL : l = y / 10) (hB : 1 = (y + b) / 10)
    (hEq : 7 + 10 * (l + 1) = 2 * y + b) :
    y = 13 ∧ l = 1 ∧ b = 1 := by
  have hy10 : 10 ≤ y := by
    by_contra hNot
    have hy9 : y ≤ 9 := by omega
    have hl0 : l = 0 := by omega
    omega
  have hl1 : l = 1 := by omega
  exact ⟨by omega, hl1, by omega⟩

/-- At the SAME zero-third entry with A3=7, the upper Q3=15 orientation
cannot continue with Q4=9. The true A/B ports force the complete
GrowingNineLowCut at5. Its existing finite endpoint theorem includes
5=K; this proof adds no caller room beyond the displayed valid indices. -/
theorem zero_third_upper_nine_impossible
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hQLow : carry Q 3 = 0)
    (hALow : carry A 3 = 1) (hA7 : A 3 = 7)
    (hQ15 : Q 3 = 15) (hQ9 : Q 4 = 9)
    (hBBack : backCarry B U 4 = 0) : False := by
  have hUV := hC.width
  have y3 := entry_ng_balance Y A (K + 1) 3 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  have yb3 := entry_backward Y (K + 1) 3 hRows.y_admissible (by omega)
  have yl3 : carry Y 4 = (Y 3 + carry Y 3) / 10 := by rfl
  have yb4 := backCarry_bounded Y (K + 1) 4 hRows.y_admissible.2.2.1
  rw [hA7, hYLow, hYBack] at y3
  rw [hYBack] at yb3
  rw [hYLow] at yl3
  obtain ⟨hy13, hyLow4, hyBack4⟩ :=
    seven_forces_y_thirteen (Y 3) (carry Y 4) (backCarry Y (K + 1) 4)
      (hRows.y_admissible.2.2.1 3 (by omega)) yb4
      (by simpa only [Nat.add_zero] using yl3)
      (by simpa only [Nat.reduceAdd] using yb3)
      (by simpa only [Nat.reduceAdd, Nat.add_zero] using y3)
  have z3 := entry_ng_balance Z Y (K + 1) 3 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  have zb3 := entry_backward Z (K + 1) 3 hRows.z_admissible (by omega)
  have zl3 : carry Z 4 = (Z 3 + carry Z 3) / 10 := by rfl
  have zb4 := backCarry_bounded Z (K + 1) 4 hRows.z_admissible.2.2.1
  rw [hy13, hZLow, hZBack] at z3
  rw [hZBack] at zb3
  rw [hZLow] at zl3
  obtain ⟨_hz6, hzLow4, hzBack4⟩ :=
    thirteen_forces_z_six (Z 3) (carry Z 4) (backCarry Z (K + 1) 4)
      (hRows.z_admissible.2.2.1 3 (by omega)) zb4 zl3
      (by simpa only [Nat.reduceAdd] using zb3)
      (by simpa only [Nat.reduceAdd, Nat.add_zero] using z3)
  have hQL4 : carry Q 4 = 1 := by
    change (Q 3 + carry Q 3) / 10 = 1
    simp only [hQ15, hQLow, Nat.reduceAdd, Nat.reduceDiv]
  have hQL5 : carry Q 5 = 1 := by
    change (Q 4 + carry Q 4) / 10 = 1
    simp only [hQ9, hQL4, Nat.reduceAdd, Nat.reduceDiv]
  have qb3 := entry_backward Q K 3 hRows.w_admissible (by omega)
  have qb4 := backCarry_bounded Q K 4 hRows.w_admissible.2.2.1
  have hQB3 : backCarry Q K 3 = 1 := by
    rw [hQ15] at qb3
    omega
  have q4 := entry_growing_balance Q Z K 4 hRows.w_admissible
    (by decide) (by omega) hRows.w_growth hRows.wz_columns
  have hZ4 : Z 4 = 5 + backCarry Q K 4 := by
    simp only [Nat.reduceSub, Nat.reduceAdd, hQ15, hQ9,
      hQL4, hQL5, hQB3] at q4
    omega
  have hz4lo : 5 ≤ Z 4 := by omega
  have hz4hi : Z 4 ≤ 6 := by omega
  have hZL5 : carry Z 5 = 0 := by
    have h : carry Z 5 = (Z 4 + carry Z 4) / 10 := by rfl
    rw [hzLow4] at h
    omega
  have z4 := entry_ng_balance Z Y (K + 1) 4 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  have zb5 := backCarry_bounded Z (K + 1) 5 hRows.z_admissible.2.2.1
  have hY4 : Y 4 = 2 * Z 4 + backCarry Z (K + 1) 5 := by
    simpa only [Nat.reduceAdd, hZL5, hzBack4, hzLow4, Nat.add_zero,
      Nat.zero_add, Nat.mul_zero] using z4
  have hy4lo : 10 ≤ Y 4 := by omega
  have hy4hi : Y 4 ≤ 13 := by omega
  have hYL5 : carry Y 5 = 1 := by
    have h : carry Y 5 = (Y 4 + carry Y 4) / 10 := by rfl
    rw [hyLow4] at h
    omega
  have y4 := entry_ng_balance Y A (K + 1) 4 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  have yb5 := backCarry_bounded Y (K + 1) 5 hRows.y_admissible.2.2.1
  have hA4eq : A 4 + 20 = 2 * Y 4 + 1 + backCarry Y (K + 1) 5 := by
    simpa only [Nat.reduceAdd, hyLow4, hyBack4, hYL5,
      Nat.reduceMul] using y4
  have ha4small : A 4 ≤ 8 := by omega
  have aB5 := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aL4 : carry A 4 = 0 := by
    change (A 3 + carry A 3) / 10 = 0
    simp only [hA7, hALow, Nat.reduceAdd, Nat.reduceDiv]
  have aL5 : carry A 5 = 0 := by
    have h : carry A 5 = (A 4 + carry A 4) / 10 := by rfl
    rw [aL4] at h
    omega
  have ab4 := entry_backward A V 4 hC.incoming_admissible (by omega)
  have aB4 : backCarry A V 4 = 0 := by omega
  have ab3 := entry_backward A V 3 hC.incoming_admissible (by omega)
  have aB3 : backCarry A V 3 = 0 := by
    rw [hA7, aB4] at ab3
    omega
  have hABmap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have a4 := entry_growing_balance A B V 4 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hABmap
  have hB4 : B 4 = A 4 + 7 := by
    simpa only [Nat.reduceSub, Nat.reduceAdd, aL5, aB3, hA7, aL4,
      aB4, Nat.add_zero, Nat.zero_add, Nat.mul_zero] using a4
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  rw [hBBack] at bb4
  have hb4small : B 4 ≤ 9 := by omega
  have ha4two : A 4 ≤ 2 := by omega
  have hz4five : Z 4 = 5 := by omega
  have hzB5 : backCarry Z (K + 1) 5 = 0 := by omega
  have hQB4 : backCarry Q K 4 = 0 := by omega
  have qb4eq := entry_backward Q K 4 hRows.w_admissible (by omega)
  have qb5 := backCarry_bounded Q K 5 hRows.w_admissible.2.2.1
  have hQB5 : backCarry Q K 5 = 0 := by
    rw [hQB4, hQ9] at qb4eq
    omega
  have hCut :
      Direct196Nongrowth.KFourGrowingNineLowObstruction.GrowingNineLowCut
        Q Z K 5 := {
    previous := by simpa only [Nat.reduceSub] using hQ9
    q_low := hQL5
    q_back := hQB5
    z_low := hZL5
    z_back := hzB5
  }
  exact Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible
    Q Z K 5 hRows.w_admissible hRows.z_admissible hRows.w_growth
    hRows.wz_columns (by decide) (by omega) hCut

/-- The old result and its existing existential tuple remain first.
Only the SAME zero-third, j=3, A3=7, Q3=15 arm is refined. Its next
Q coefficient is not nine, so any retained FirstHighCut is at most4.
The old zero-third minimum bound then leaves m=4; m<=j is not claimed.
No original29 input or earlier result field is changed. -/
theorem same_supplied_zero_third_upper_nine
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4)) := by
  have hOld := same_supplied_zero_third_initial_six
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hBase := hOld.1
  have hSelected := hBase.1.1.1.2.selected_old_third
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero j k hTail hj hA7 hQ15
  subst j
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hMK : M = K + 1 := by omega
  have hVK : V = K + 1 := by omega
  obtain ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh, _hY0, _hY1,
    _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩ := hp.1.2
  have hYLow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hNine | hFourteen
    · exact hNine.2.1
    · have hY2 := hSelected.1
      have hY14 := hFourteen.1
      omega
  have hYBack : backCarry (columnSum y M) (K + 1) 3 = 1 := by
    change carry (columnSum y M) (K + 1 - 3) = 1
    rw [← hMK]
    exact hYback
  have hZLow : carry (columnSum z R) 3 = 1 := hSelected.2.2.1
  have hZBack : backCarry (columnSum z R) (K + 1) 3 = 0 := by
    change carry (columnSum z R) (K + 1 - 3) = 0
    rw [← hRK]
    exact hSelected.2.2.2.1
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, _hCut, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, _hBalance, _hEmission, _hTripleCut, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hNotNine : columnSum w K 4 ≠ 9 := by
    intro hQ9
    rcases hCoupled with hZeroPorts | hNinePorts
    · obtain ⟨hK6, _hQ2, _hP2, _hPLow, _hPBack, _hw2, _hwh2,
        hQLow, _hQB2, _hQB3, _hz2, _hzh2⟩ := hZeroPorts
      exact zero_third_upper_nine_impossible
        (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) K V U hRows hC hVK
        (by omega) hYLow hYBack hZLow hZBack hQLow
        hIncoming.low hA7 hQ15 hQ9 hBBack
    · have hQ2Nine := hNinePorts.2.1
      omega
  refine ⟨hNotNine, ?_⟩
  intro m hFirst
  by_contra hNot
  have hAfter : 4 < m := by omega
  have hOdd : columnSum w K 3 % 2 = 1 := by
    simp only [hQ15, Nat.reduceMod]
  have hQ9 := first_high_odd_locks_suffix
    (columnSum v J) (columnSum w K) (columnSum z R)
    (columnSum y M) (columnSum x V) K 3 m 3 4
    hRows hFirst (by omega) hOdd (by decide) hAfter
  exact hNotNine hQ9


/-- This is a direct application of the existing FirstHighCut.previous
field. At minimum4 its preceding Q coefficient is odd. -/
theorem first_high_at_four_previous_odd
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4) : Q 3 % 2 = 1 := by
  have hmK := hFirst.valid
  have hQ3 := hRows.pw_columns 3 (by omega)
  rcases hFirst.previous (by decide) with hSmall | hNine
  · have he := hSmall.2.2
    simp only [Nat.reduceSub] at he
    rw [hQ3] at he
    omega
  · have he := hNine.2.2
    simp only [Nat.reduceSub] at he
    rw [hQ3] at he
    omega

/-- The whole previous original29 result is preserved. For the SAME
zero-third minimum, the Q3=6 orientation stays strictly after4. In the
j=3/A3=7/Q3=15 orientation the old upper-nine exclusion leaves exactly
m=4. Neither alternative supplies a general m<=j assertion. -/
theorem same_supplied_zero_third_boundary_split
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4)) := by
  have hOld := same_supplied_zero_third_upper_nine
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst
  have hSaved := hKeep
  obtain ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9, _hv, _hVW,
    _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩ := hSaved
  have hJK : J = K := hVPrefix.width
  have hFour : 4 ≤ m := by
    rcases hCoupled with hZeroPorts | hNinePorts
    · obtain ⟨_hK6, _hQ2, _hP2, _hPLow, hPBack, _hw2, _hwh2,
        _hQLow, _hQB2, _hQB3, _hz2, _hzh2⟩ := hZeroPorts
      have hBack : carry (columnSum v J) (K - 3) = 0 := by
        simpa only [hJK] using hPBack
      by_contra hNot
      have hStart := hFirst.start
      have hm3 : m = 3 := by omega
      have hReflect := hFirst.reflected
      rw [hm3] at hReflect
      omega
    · have hQ9 := hNinePorts.2.1
      omega
  refine ⟨hFour, ?_, ?_⟩
  · intro hSix
    by_contra hNot
    have hm4 : m = 4 := by omega
    have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
      simpa only [hm4] using hFirst
    have hOdd := first_high_at_four_previous_odd
      (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K hRows hFirst4
    rw [hSix] at hOdd
    omega
  · intro j k hTail hj hA7 hQ15
    have hBound := (hOld.2 w K v J hKeep hRows hZero
      j k hTail hj hA7 hQ15).2 m hFirst
    omega


private theorem boundary_small_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hq : q i ≤ 8) :
    carry q (i + 1) = 0 ∧ backCarry q L i = 0 := by
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hb := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hr := entry_backward q L i ha hi
  exact ⟨by omega, by omega⟩

private theorem boundary_large_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hq : 10 ≤ q i) :
    carry q (i + 1) = 1 ∧ backCarry q L i = 1 := by
  have hu := ha.2.2.1 i hi
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hb := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hr := entry_backward q L i ha hi
  exact ⟨by omega, by omega⟩

/-- The actual final-low field fixes the reflected E bit after the
5,13 emission pair. This consumes the same three nongrowing row joins;
it is not a FourResetCut assumption. -/
theorem terminal_five_thirteen_reflected_zero
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 1 < L)
    (hCut : TripleLowCut E L i)
    (hFive : E i = 5) (hThirteen : E (i + 1) = 13) :
    backCarry E L (i + 2) = 0 ∧
      row1 E L (i + 1) = 6 ∧ row2 E L (i + 1) ≤ 14 := by
  let F := row1 E L
  let H := row2 E L
  let D := row3 E L
  have hF : Admissible L F := by
    simpa only [F, row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have hH : Admissible L H := by
    simpa only [H, F, row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next F L hF
  have e0 := boundary_small_ports E L i hLow.admissible (by omega) (by omega)
  have e1 := boundary_large_ports E L (i + 1) hLow.admissible hRoom (by omega)
  have eL0 : carry E i = 0 := hCut.1
  have eL1 : carry E (i + 1) = 0 := e0.1
  have eL2 : carry E (i + 2) = 1 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using e1.1
  have eB0 : backCarry E L i = 0 := e0.2
  have eB1 : backCarry E L (i + 1) = 1 := e1.2
  have eB2 := backCarry_bounded E L (i + 2) hLow.admissible.2.2.1
  have ef0 := entry_ng_balance E F L i hLow.admissible (by omega)
    hLow.source_nongrowing (by intro k hk; rfl)
  have ef1 := entry_ng_balance E F L (i + 1) hLow.admissible hRoom
    hLow.source_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at ef1
  have hF0 : F i = 11 := by omega
  have hF1 : F (i + 1) = 6 + backCarry E L (i + 2) := by omega
  have f0 := boundary_large_ports F L i hF (by omega) (by omega)
  have f1 := boundary_small_ports F L (i + 1) hF hRoom (by omega)
  have fL1 : carry F (i + 1) = 1 := f0.1
  have fL2 : carry F (i + 2) = 0 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using f1.1
  have fB1 : backCarry F L (i + 1) = 0 := f1.2
  have fB2 := backCarry_bounded F L (i + 2) hF.2.2.1
  have fh1 := entry_ng_balance F H L (i + 1) hF hRoom
    hLow.first_nongrowing (by intro k hk; rfl)
  have hd1 := entry_ng_balance H D L (i + 1) hH hRoom
    hLow.second_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at fh1 hd1
  have hL2 := carry_bounded H L hH.2.2.1 (i + 2) (by omega)
  have hB1 := backCarry_bounded H L (i + 1) hH.2.2.1
  have hD1 : D (i + 1) ≤ 9 := hLow.whole_low (i + 1) hRoom
  have hH1 : H (i + 1) ≤ 14 := by omega
  have hBack : backCarry E L (i + 2) = 0 := by omega
  exact ⟨hBack, by omega, hH1⟩

/-- The 5,14 emission pair cannot be followed by a coefficient at most10
under the actual three nongrowing terminal joins. The contradiction is
at the SAME final row column i+1, where its coefficient would be18. -/
theorem terminal_five_fourteen_next_gt_ten
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 2 < L)
    (hCut : TripleLowCut E L i)
    (hFive : E i = 5) (hFourteen : E (i + 1) = 14) :
    10 < E (i + 2) := by
  by_contra hNot
  have hNext : E (i + 2) ≤ 10 := by omega
  let F := row1 E L
  let H := row2 E L
  let D := row3 E L
  have hF : Admissible L F := by
    simpa only [F, row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have hH : Admissible L H := by
    simpa only [H, F, row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next F L hF
  have e0 := boundary_small_ports E L i hLow.admissible (by omega) (by omega)
  have e1 := boundary_large_ports E L (i + 1) hLow.admissible (by omega) (by omega)
  have eL0 : carry E i = 0 := hCut.1
  have eL1 : carry E (i + 1) = 0 := e0.1
  have eL2 : carry E (i + 2) = 1 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using e1.1
  have eB0 : backCarry E L i = 0 := e0.2
  have eB1 : backCarry E L (i + 1) = 1 := e1.2
  have eB2 := backCarry_bounded E L (i + 2) hLow.admissible.2.2.1
  have eB3 := backCarry_bounded E L (i + 3) hLow.admissible.2.2.1
  have ef0 := entry_ng_balance E F L i hLow.admissible (by omega)
    hLow.source_nongrowing (by intro k hk; rfl)
  have ef1 := entry_ng_balance E F L (i + 1) hLow.admissible (by omega)
    hLow.source_nongrowing (by intro k hk; rfl)
  have ef2 := entry_ng_balance E F L (i + 2) hLow.admissible hRoom
    hLow.source_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at ef1 ef2
  have hF0 : F i = 11 := by omega
  have hF1 : F (i + 1) = 8 + backCarry E L (i + 2) := by omega
  have f0 := boundary_large_ports F L i hF (by omega) (by omega)
  have fL0 : carry F i = 0 := hCut.2.1
  have fL1 : carry F (i + 1) = 1 := f0.1
  have fB0 : backCarry F L i = 1 := f0.2
  have fB2 := backCarry_bounded F L (i + 2) hF.2.2.1
  have fB3 := backCarry_bounded F L (i + 3) hF.2.2.1
  have fh0 := entry_ng_balance F H L i hF (by omega)
    hLow.first_nongrowing (by intro k hk; rfl)
  have fh1 := entry_ng_balance F H L (i + 1) hF (by omega)
    hLow.first_nongrowing (by intro k hk; rfl)
  have fh2 := entry_ng_balance F H L (i + 2) hF hRoom
    hLow.first_nongrowing (by intro k hk; rfl)
  have hd1 := entry_ng_balance H D L (i + 1) hH (by omega)
    hLow.second_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at fh1 fh2 hd1
  have hL2bound := carry_bounded H L hH.2.2.1 (i + 2) (by omega)
  have hB1bound := backCarry_bounded H L (i + 1) hH.2.2.1
  have hD1 : D (i + 1) ≤ 9 := hLow.whole_low (i + 1) (by omega)
  have hH1bound : H (i + 1) ≤ 14 := by omega
  have heB2 : backCarry E L (i + 2) = 1 := by
    by_contra hNotOne
    have heZero : backCarry E L (i + 2) = 0 := by omega
    have hFEight : F (i + 1) = 8 := by omega
    have f1 := boundary_small_ports F L (i + 1) hF (by omega) (by omega)
    have fL2 : carry F (i + 2) = 0 := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using f1.1
    have fB1 : backCarry F L (i + 1) = 0 := f1.2
    omega
  have hFNine : F (i + 1) = 9 := by omega
  have eBack2 := entry_backward E L (i + 2) hLow.admissible hRoom
  simp only [Nat.add_assoc, Nat.reduceAdd] at eBack2
  have heNextLower : 9 ≤ E (i + 2) := by omega
  have eL3 : carry E (i + 3) = 1 := by
    have h : carry E (i + 3) = (E (i + 2) + carry E (i + 2)) / 10 := by rfl
    omega
  have hF2 : F (i + 2) ≤ 2 := by omega
  have f2 := boundary_small_ports F L (i + 2) hF hRoom (by omega)
  have fL3 : carry F (i + 3) = 0 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using f2.1
  have fB2zero : backCarry F L (i + 2) = 0 := f2.2
  have fL2 : carry F (i + 2) = 1 := by
    have h : carry F (i + 2) = (F (i + 1) + carry F (i + 1)) / 10 := by rfl
    omega
  have fBack1 := entry_backward F L (i + 1) hF (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at fBack1
  have fB1 : backCarry F L (i + 1) = 0 := by omega
  have hH0 : H i = 2 := by omega
  have hH1 : H (i + 1) = 9 := by omega
  have hH2 : H (i + 2) ≤ 6 := by omega
  have hL0 : carry H i = 0 := hCut.2.2
  have hL1 : carry H (i + 1) = 0 := by
    have h : carry H (i + 1) = (H i + carry H i) / 10 := by rfl
    omega
  have hL2 : carry H (i + 2) = 0 := by
    have h : carry H (i + 2) = (H (i + 1) + carry H (i + 1)) / 10 := by rfl
    omega
  have h2 := boundary_small_ports H L (i + 2) hH hRoom (by omega)
  have hB2 : backCarry H L (i + 2) = 0 := h2.2
  have hBack1 := entry_backward H L (i + 1) hH (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hBack1
  have hB1 : backCarry H L (i + 1) = 0 := by omega
  have hDEighteen : D (i + 1) = 18 := by omega
  omega

/-- The actual incoming and outgoing equations give E5<=10 in the
A3=7,A4=10,E4=14 branch. The retained final-low field gives E5>10.
No FourResetCut or extra original-caller room premise is used. -/
theorem zero_third_boundary_fourteen_impossible
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hA10 : A 4 = 10)
    (hE5 : E 3 = 5) (hE14 : E 4 = 14)
    (hTriple : TripleLowCut E (U + 1) 3)
    (hBBack : backCarry B U 4 = 0) : False := by
  have hUV := hC.width
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have a3 := boundary_small_ports A V 3 hC.incoming_admissible
    (by omega) (by omega)
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL4 : carry A 4 = 0 := a3.1
  have aL5 : carry A 5 = 1 := a4.1
  have aB3 : backCarry A V 3 = 0 := hIncoming.back
  have aB4 : backCarry A V 4 = 1 := a4.2
  have hA2 : A 2 = 9 := by
    simpa only [Nat.reduceSub] using hIncoming.previous
  have ab2 := entry_backward A V 2 hC.incoming_admissible (by omega)
  have aB2 : backCarry A V 2 = 0 := by omega
  have ab3 := entry_growing_balance A B V 3 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  have ab4 := entry_growing_balance A B V 4 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab3 ab4
  have aL3 : carry A 3 = 1 := hIncoming.low
  have hB3 : B 3 = 17 := by omega
  have hB4 : B 4 = 8 := by omega
  have b3 := boundary_large_ports B U 3 hC.outgoing.source_admissible
    (by omega) (by omega)
  have b4 := boundary_small_ports B U 4 hC.outgoing.source_admissible
    (by omega) (by omega)
  have bL3 : carry B 3 = 0 := hNine.source_low
  have bB3 : backCarry B U 3 = 1 := hNine.source_back
  have bL4 : carry B 4 = 1 := b3.1
  have bL5 : carry B 5 = 0 := b4.1
  have bB5 := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have bg3 := entry_ng_balance B G U 3 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  have bg4 := entry_ng_balance B G U 4 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg3 bg4
  have hG3 : G 3 = 14 := by omega
  have hG4eq : G 4 = 17 + backCarry B U 5 := by omega
  have g3 := boundary_large_ports G U 3 hC.outgoing.middle_admissible
    (by omega) (by omega)
  have g4 := boundary_large_ports G U 4 hC.outgoing.middle_admissible
    (by omega) (by omega)
  have gL4 : carry G 4 = 1 := g3.1
  have gB3 : backCarry G U 3 = 1 := g3.2
  have gL5 : carry G 5 = 1 := g4.1
  have gB4 : backCarry G U 4 = 1 := g4.2
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have hG4 : G 4 = 18 := by omega
  have hbB5 : backCarry B U 5 = 1 := by omega
  have aB5 := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have hA5 := hC.incoming_admissible.2.2.1 5 hRoom
  have aL6eq : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have hB5eq : B 5 + 10 * carry A 6 = A 5 + 1 + backCarry A V 5 := by omega
  have hB5upper : B 5 ≤ 10 := by
    by_cases hSmall : A 5 ≤ 8
    · omega
    · have hL6 : carry A 6 = 1 := by omega
      omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have bB6 := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have hB5lower : 9 ≤ B 5 := by omega
  have bL6eq : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at bg5 ge5
  have gB5 := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have hE5upper : E 5 ≤ 10 := by
    have hCases : B 5 = 9 ∨ B 5 = 10 := by omega
    rcases hCases with hNine5 | hTen5
    · have hbL6 : carry B 6 = 0 := by omega
      have hbB6 : backCarry B U 6 = 1 := by omega
      have hG5 : G 5 = 9 := by omega
      have hgL6 : carry G 6 = 1 := by omega
      omega
    · have hbL6 : carry B 6 = 1 := by omega
      have hG5 : G 5 ≤ 1 := by omega
      have g5 := boundary_small_ports G U 5 hC.outgoing.middle_admissible
        (by omega) (by omega)
      have hgL6 : carry G 6 = 0 := g5.1
      have hgB5 : backCarry G U 5 = 0 := g5.2
      omega
  have hTooLarge := terminal_five_fourteen_next_gt_ten E (U + 1) 3
    hC.final_low (by omega) hTriple hE5 hE14
  omega

/-- Complete next-cell alternatives for the upper zero-third boundary.
The final-low equation removes the E4=14 cell. Both true Q/Z
orientations and both surviving Y/A alternatives remain correlated. -/
theorem zero_third_upper_boundary_final_low
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hQLow : carry Q 3 = 0)
    (hIncoming : IncomingNineCut A V 3) (hA7 : A 3 = 7)
    (hQ15 : Q 3 = 15) (hBBack : backCarry B U 4 = 0)
    (hNine : NineCut B G U 3)
    (hTriple : TripleLowCut E (U + 1) 3) (hE5 : E 3 = 5) :
    (Q 4 = 1 ∨ Q 4 = 10) ∧ Z 4 = 7 ∧
      ((Y 4 = 14 ∧ A 4 = 10 ∧ B 4 = 8 ∧ G 4 = 17 ∧ E 4 = 13 ∧
        backCarry Z (K + 1) 5 = 0 ∧ backCarry Y (K + 1) 5 = 1 ∧
        backCarry E (U + 1) 5 = 0) ∨
       (Y 4 = 15 ∧ A 4 = 11 ∧ B 4 = 9 ∧ G 4 = 9 ∧ (E 4 = 4 ∨ E 4 = 5) ∧
        backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 0)) := by
  have hUV := hC.width
  have y3 := entry_ng_balance Y A (K + 1) 3 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  have yb3 := entry_backward Y (K + 1) 3 hRows.y_admissible (by omega)
  have yl3 : carry Y 4 = (Y 3 + carry Y 3) / 10 := by rfl
  have yb4 := backCarry_bounded Y (K + 1) 4 hRows.y_admissible.2.2.1
  rw [hA7, hYLow, hYBack] at y3
  rw [hYBack] at yb3
  rw [hYLow] at yl3
  obtain ⟨hy13, hyLow4, hyBack4⟩ :=
    seven_forces_y_thirteen (Y 3) (carry Y 4) (backCarry Y (K + 1) 4)
      (hRows.y_admissible.2.2.1 3 (by omega)) yb4
      (by simpa only [Nat.add_zero] using yl3)
      (by simpa only [Nat.reduceAdd] using yb3)
      (by simpa only [Nat.reduceAdd, Nat.add_zero] using y3)
  have z3 := entry_ng_balance Z Y (K + 1) 3 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  have zb3 := entry_backward Z (K + 1) 3 hRows.z_admissible (by omega)
  have zl3 : carry Z 4 = (Z 3 + carry Z 3) / 10 := by rfl
  have zb4 := backCarry_bounded Z (K + 1) 4 hRows.z_admissible.2.2.1
  rw [hy13, hZLow, hZBack] at z3
  rw [hZBack] at zb3
  rw [hZLow] at zl3
  obtain ⟨_hz6, hzLow4, hzBack4⟩ :=
    thirteen_forces_z_six (Z 3) (carry Z 4) (backCarry Z (K + 1) 4)
      (hRows.z_admissible.2.2.1 3 (by omega)) zb4 zl3
      (by simpa only [Nat.reduceAdd] using zb3)
      (by simpa only [Nat.reduceAdd, Nat.add_zero] using z3)

  have hALow : carry A 3 = 1 := hIncoming.low
  have hNotNine : Q 4 ≠ 9 := by
    intro hNine4
    exact zero_third_upper_nine_impossible P Q Z Y A B G E K V U
      hRows hC hVK hK hYLow hYBack hZLow hZBack hQLow
      hALow hA7 hQ15 hNine4 hBBack
  have hQL4 : carry Q 4 = 1 := by
    change (Q 3 + carry Q 3) / 10 = 1
    simp only [hQ15, hQLow, Nat.reduceAdd, Nat.reduceDiv]
  have qb3 := entry_backward Q K 3 hRows.w_admissible (by omega)
  have qb4 := backCarry_bounded Q K 4 hRows.w_admissible.2.2.1
  have hQB3 : backCarry Q K 3 = 1 := by
    rw [hQ15] at qb3
    omega
  have hQ4 := hRows.w_admissible.2.2.1 4 (by omega)
  have ql5 : carry Q 5 = (Q 4 + carry Q 4) / 10 := by rfl
  have q4 := entry_growing_balance Q Z K 4 hRows.w_admissible
    (by decide) (by omega) hRows.w_growth hRows.wz_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at q4
  have hQRelation :
      (Q 4 ≤ 8 ∧ Z 4 = Q 4 + 6) ∨ (10 ≤ Q 4 ∧ Z 4 + 3 = Q 4) := by
    by_cases hSmall : Q 4 ≤ 8
    · have qp := boundary_small_ports Q K 4 hRows.w_admissible (by omega) hSmall
      have hQL5 : carry Q 5 = 0 := qp.1
      have hQB4 : backCarry Q K 4 = 0 := qp.2
      exact Or.inl ⟨hSmall, by omega⟩
    · have hLarge : 10 ≤ Q 4 := by omega
      have qp := boundary_large_ports Q K 4 hRows.w_admissible (by omega) hLarge
      have hQL5 : carry Q 5 = 1 := qp.1
      have hQB4 : backCarry Q K 4 = 1 := qp.2
      exact Or.inr ⟨hLarge, by omega⟩
  have hz4lo : 6 ≤ Z 4 := by rcases hQRelation with h | h <;> omega
  have zb4eq := entry_backward Z (K + 1) 4 hRows.z_admissible (by omega)
  have zb5 := backCarry_bounded Z (K + 1) 5 hRows.z_admissible.2.2.1
  have hz4hi : Z 4 ≤ 9 := by omega
  have hZL5 : carry Z 5 = 0 := by
    have h : carry Z 5 = (Z 4 + carry Z 4) / 10 := by rfl
    omega
  have z4 := entry_ng_balance Z Y (K + 1) 4 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at z4
  have hY4 : Y 4 = 2 * Z 4 + backCarry Z (K + 1) 5 := by omega
  have hy4lo : 12 ≤ Y 4 := by omega
  have hy4hi := hRows.y_admissible.2.2.1 4 (by omega)
  have hYL5 : carry Y 5 = 1 := by
    have h : carry Y 5 = (Y 4 + carry Y 4) / 10 := by rfl
    omega
  have y4 := entry_ng_balance Y A (K + 1) 4 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  have yb5 := backCarry_bounded Y (K + 1) 5 hRows.y_admissible.2.2.1
  simp only [Nat.reduceAdd] at y4
  have hA4eq : A 4 + 20 = 2 * Y 4 + 1 + backCarry Y (K + 1) 5 := by omega
  have ha4lo : 5 ≤ A 4 := by omega
  have ha4hi := hC.incoming_admissible.2.2.1 4 (by omega)
  have aB4 := backCarry_bounded A V 4 hC.incoming_admissible.2.2.1
  have aL4 : carry A 4 = 0 := by
    have h : carry A 4 = (A 3 + carry A 3) / 10 := by rfl
    omega
  have aB3 : backCarry A V 3 = 0 := hIncoming.back
  have aL5eq : carry A 5 = (A 4 + carry A 4) / 10 := by rfl
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab4 := entry_growing_balance A B V 4 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab4
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  have hB4small : B 4 ≤ 9 := by omega
  have ha4ten : 10 ≤ A 4 := by
    by_contra hNot
    have aL5zero : carry A 5 = 0 := by omega
    omega
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible (by omega) ha4ten
  have aL5 : carry A 5 = 1 := a4.1
  have aB4one : backCarry A V 4 = 1 := a4.2
  have ha4eleven : A 4 ≤ 11 := by omega
  have hZSeven : Z 4 = 7 := by omega
  have hQCases : Q 4 = 1 ∨ Q 4 = 10 := by
    rcases hQRelation with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hA2 : A 2 = 9 := by simpa only [Nat.reduceSub] using hIncoming.previous
  have ab2 := entry_backward A V 2 hC.incoming_admissible (by omega)
  have aB2 : backCarry A V 2 = 0 := by omega
  have ab3 := entry_growing_balance A B V 3 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab3
  have hB3 : B 3 = 17 := by omega
  have b3 := boundary_large_ports B U 3 hC.outgoing.source_admissible
    (by omega) (by omega)
  have bL3 : carry B 3 = 0 := hNine.source_low
  have bB3 : backCarry B U 3 = 1 := hNine.source_back
  have bL4 : carry B 4 = 1 := b3.1
  have bg3 := entry_ng_balance B G U 3 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  have bg4 := entry_ng_balance B G U 4 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg3 bg4
  have hG3 : G 3 = 14 := by omega
  have g3 := boundary_large_ports G U 3 hC.outgoing.middle_admissible
    (by omega) (by omega)
  have gL4 : carry G 4 = 1 := g3.1
  have gB3 : backCarry G U 3 = 1 := g3.2
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have bB5 := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have gB4 := backCarry_bounded G U 4 hC.outgoing.middle_admissible.2.2.1
  have bL5eq : carry B 5 = (B 4 + carry B 4) / 10 := by rfl
  have gL5eq : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
  refine ⟨hQCases, hZSeven, ?_⟩
  have hACases : A 4 = 10 ∨ A 4 = 11 := by omega
  rcases hACases with hTen | hEleven
  · have hYFourteen : Y 4 = 14 := by omega
    have hZB5 : backCarry Z (K + 1) 5 = 0 := by omega
    have hYB5 : backCarry Y (K + 1) 5 = 1 := by omega
    have hBEight : B 4 = 8 := by omega
    have bL5 : carry B 5 = 0 := by omega
    have hG4eq : G 4 = 17 + backCarry B U 5 := by omega
    have g4 := boundary_large_ports G U 4 hC.outgoing.middle_admissible
      (by omega) (by omega)
    have gL5 : carry G 5 = 1 := g4.1
    have gB4one : backCarry G U 4 = 1 := g4.2
    have hENotFourteen : E 4 ≠ 14 := by
      intro hFourteen
      exact zero_third_boundary_fourteen_impossible A B G E V U
        hC (by omega) hIncoming hNine hA7 hTen hE5 hFourteen hTriple hBBack
    have hEThirteen : E 4 = 13 := by omega
    have hGSeventeen : G 4 = 17 := by omega
    have hTerminal := terminal_five_thirteen_reflected_zero E (U + 1) 3
      hC.final_low (by omega) hTriple hE5 hEThirteen
    exact Or.inl ⟨hYFourteen, hTen, hBEight, hGSeventeen, hEThirteen,
      hZB5, hYB5, hTerminal.1⟩
  · have hYFifteen : Y 4 = 15 := by omega
    have hZB5 : backCarry Z (K + 1) 5 = 1 := by omega
    have hYB5 : backCarry Y (K + 1) 5 = 0 := by omega
    have hBNine : B 4 = 9 := by omega
    have bL5 : carry B 5 = 1 := by omega
    have bB5zero : backCarry B U 5 = 0 := by omega
    have hGNine : G 4 = 9 := by omega
    have gL5 : carry G 5 = 1 := by omega
    have hECases : E 4 = 4 ∨ E 4 = 5 := by omega
    exact Or.inr ⟨hYFifteen, hEleven, hBNine, hGNine, hECases, hZB5, hYB5⟩

/-- The complete previous result is retained first. The SAME original29
zero-third upper boundary loses the E4=14 alternative through final_low.
Both Q/Z orientations, the two remaining correlated Y/A rows, the Q3=6
orientation, and every other old arm are retained. -/
theorem same_supplied_zero_third_final_low_boundary
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0))) := by
  have hOld := same_supplied_zero_third_boundary_split
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUpper := hOld.1
  have hInitial := hUpper.1
  have hBase := hInitial.1
  have hSelected := hBase.1.1.1.2.selected_old_third
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero j k hTail hj hA7 hQ15
  subst j
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hMK : M = K + 1 := by omega
  have hVK : V = K + 1 := by omega
  obtain ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh, _hY0, _hY1,
    _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩ := hp.1.2
  have hYLow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hNine | hFourteen
    · exact hNine.2.1
    · have hY2 := hSelected.1
      have hY14 := hFourteen.1
      omega
  have hYBack : backCarry (columnSum y M) (K + 1) 3 = 1 := by
    change carry (columnSum y M) (K + 1 - 3) = 1
    rw [← hMK]
    exact hYback
  have hZLow : carry (columnSum z R) 3 = 1 := hSelected.2.2.1
  have hZBack : backCarry (columnSum z R) (K + 1) 3 = 0 := by
    change carry (columnSum z R) (K + 1 - 3) = 0
    rw [← hRK]
    exact hSelected.2.2.2.1
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, hBalance, _hEmission, hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hE5 : columnSum e L 3 = 5 := by
    rw [hA7, hBBack] at hBalance
    omega
  rcases hCoupled with hZeroPorts | hNinePorts
  · obtain ⟨hK6, _hQ2, _hP2, _hPLow, _hPBack, _hw2, _hwh2,
      hQLow, _hQB2, _hQB3, _hz2, _hzh2⟩ := hZeroPorts
    exact zero_third_upper_boundary_final_low
      (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) K V U
      hRows hC hVK (by omega) hYLow hYBack hZLow hZBack hQLow
      hIncoming hA7 hQ15 hBBack hNine hTriple hE5
  · have hQ9 := hNinePorts.2.1
    omega


private theorem next_terminal_point_bounds
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hi : i < L) :
    row1 E L i ≤ 17 ∧ row2 E L i ≤ 14 := by
  have haF : Admissible L (row1 E L) := by
    simpa only [nextWidth, hLow.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [nextWidth, hLow.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have hidx : L - (i + 1) = L - 1 - i := by omega
  have hf := next_column_no_overflow (row1 E L) L i hi haF.2.2.2.1
    hLow.first_nongrowing
  have hh := next_column_no_overflow (row2 E L) L i hi haH.2.2.2.1
    hLow.second_nongrowing
  have fEq :
      row2 E L i + 10 * (carry (row1 E L) (i + 1) + backCarry (row1 E L) L i) =
        2 * row1 E L i + carry (row1 E L) i + backCarry (row1 E L) L (i + 1) := by
    simpa only [row2, backCarry, hidx] using hf
  have hEq :
      row3 E L i + 10 * (carry (row2 E L) (i + 1) + backCarry (row2 E L) L i) =
        2 * row2 E L i + carry (row2 E L) i + backCarry (row2 E L) L (i + 1) := by
    simpa only [row3, backCarry, hidx] using hh
  have fl := carry_bounded (row1 E L) L haF.2.2.1 (i + 1) (by omega)
  have fb := backCarry_bounded (row1 E L) L i haF.2.2.1
  have hl := carry_bounded (row2 E L) L haH.2.2.1 (i + 1) (by omega)
  have hb := backCarry_bounded (row2 E L) L i haH.2.2.1
  have hd := hLow.whole_low i hi
  have hH : row2 E L i ≤ 14 := by omega
  exact ⟨by omega, hH⟩

private theorem next_terminal_thirteen_outcomes
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 2 < L)
    (hCut : TripleLowCut E L i)
    (hFive : E i = 5) (hThirteen : E (i + 1) = 13)
    (hSeven : E (i + 2) = 7 → backCarry E L (i + 3) = 1) :
    (E (i + 2) = 7 →
      backCarry E L (i + 3) = 1 ∧
      row1 E L (i + 2) = 16 ∧
      row2 E L (i + 2) = 12 + backCarry (row1 E L) L (i + 3) ∧
      row3 E L (i + 2) =
        5 + 2 * backCarry (row1 E L) L (i + 3) +
          backCarry (row2 E L) L (i + 3)) ∧
    (E (i + 2) = 8 →
      backCarry E L (i + 3) = 0 ∧
      backCarry (row1 E L) L (i + 3) = 0 ∧
      backCarry (row2 E L) L (i + 3) = 0 ∧
      row1 E L (i + 2) = 17 ∧ row2 E L (i + 2) = 14 ∧
      row3 E L (i + 2) = 9) ∧
    (E (i + 2) = 9 →
      backCarry E L (i + 3) = 0 ∧
      backCarry (row1 E L) L (i + 3) = 1 ∧
      row1 E L (i + 2) = 9 ∧ row2 E L (i + 2) = 9 ∧
      row3 E L (i + 2) + 9 * backCarry (row2 E L) L (i + 3) = 9) := by
  let F := row1 E L
  let H := row2 E L
  let D := row3 E L
  have hF : Admissible L F := by
    simpa only [F, row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have hH : Admissible L H := by
    simpa only [H, F, row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next F L hF
  have hPrior := terminal_five_thirteen_reflected_zero E L i
    hLow (by omega) hCut hFive hThirteen
  have eB2 : backCarry E L (i + 2) = 0 := hPrior.1
  have hF1 : F (i + 1) = 6 := hPrior.2.1
  have e0 := boundary_small_ports E L i hLow.admissible (by omega) (by omega)
  have e1 := boundary_large_ports E L (i + 1) hLow.admissible (by omega) (by omega)
  have eL0 : carry E i = 0 := hCut.1
  have eL1 : carry E (i + 1) = 0 := e0.1
  have eL2 : carry E (i + 2) = 1 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using e1.1
  have eB0 : backCarry E L i = 0 := e0.2
  have eB1 : backCarry E L (i + 1) = 1 := e1.2
  have ef0 := entry_ng_balance E F L i hLow.admissible (by omega)
    hLow.source_nongrowing (by intro k hk; rfl)
  have hF0 : F i = 11 := by omega
  have f0 := boundary_large_ports F L i hF (by omega) (by omega)
  have f1 := boundary_small_ports F L (i + 1) hF (by omega) (by omega)
  have fL0 : carry F i = 0 := hCut.2.1
  have fL1 : carry F (i + 1) = 1 := f0.1
  have fB0 : backCarry F L i = 1 := f0.2
  have fL2 : carry F (i + 2) = 0 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using f1.1
  have fB1 : backCarry F L (i + 1) = 0 := f1.2
  have fB2 := backCarry_bounded F L (i + 2) hF.2.2.1
  have fB3 := backCarry_bounded F L (i + 3) hF.2.2.1
  have hB3 := backCarry_bounded H L (i + 3) hH.2.2.1
  have fh0 := entry_ng_balance F H L i hF (by omega)
    hLow.first_nongrowing (by intro k hk; rfl)
  have fh1 := entry_ng_balance F H L (i + 1) hF (by omega)
    hLow.first_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at fh1
  have hH0 : H i = 2 := by omega
  have hH1 : H (i + 1) = 13 + backCarry F L (i + 2) := by omega
  have hL0 : carry H i = 0 := hCut.2.2
  have hL1 : carry H (i + 1) = 0 := by
    have h : carry H (i + 1) = (H i + carry H i) / 10 := by rfl
    omega
  have hL2 : carry H (i + 2) = 1 := by
    have h : carry H (i + 2) = (H (i + 1) + carry H (i + 1)) / 10 := by rfl
    omega
  have ef2 := entry_ng_balance E F L (i + 2) hLow.admissible hRoom
    hLow.source_nongrowing (by intro k hk; rfl)
  have fh2 := entry_ng_balance F H L (i + 2) hF hRoom
    hLow.first_nongrowing (by intro k hk; rfl)
  have hd2 := entry_ng_balance H D L (i + 2) hH hRoom
    hLow.second_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at ef2 fh2 hd2
  have eL3eq : carry E (i + 3) = (E (i + 2) + carry E (i + 2)) / 10 := by rfl
  have fL3eq : carry F (i + 3) = (F (i + 2) + carry F (i + 2)) / 10 := by rfl
  have hL3eq : carry H (i + 3) = (H (i + 2) + carry H (i + 2)) / 10 := by rfl
  have eBack2 := entry_backward E L (i + 2) hLow.admissible hRoom
  have fBack2 := entry_backward F L (i + 2) hF hRoom
  have hBack2 := entry_backward H L (i + 2) hH hRoom
  simp only [Nat.add_assoc, Nat.reduceAdd] at eBack2 fBack2 hBack2
  have eB3 := backCarry_bounded E L (i + 3) hLow.admissible.2.2.1
  have hBounds := next_terminal_point_bounds E L (i + 2) hLow hRoom
  have hF2bound : F (i + 2) ≤ 17 := hBounds.1
  have hH2bound : H (i + 2) ≤ 14 := hBounds.2
  have hD2bound : D (i + 2) ≤ 9 := hLow.whole_low (i + 2) hRoom
  refine ⟨?_, ?_, ?_⟩
  · intro hE7
    have heB3 : backCarry E L (i + 3) = 1 := hSeven hE7
    have heL3 : carry E (i + 3) = 0 := by omega
    have hFSixteen : F (i + 2) = 16 := by omega
    have fp := boundary_large_ports F L (i + 2) hF hRoom (by omega)
    have hfL3 : carry F (i + 3) = 1 := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using fp.1
    have hfB2 : backCarry F L (i + 2) = 1 := fp.2
    have hHTwelve : H (i + 2) = 12 + backCarry F L (i + 3) := by omega
    have hp := boundary_large_ports H L (i + 2) hH hRoom (by omega)
    have hhL3 : carry H (i + 3) = 1 := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using hp.1
    have hhB2 : backCarry H L (i + 2) = 1 := hp.2
    exact ⟨heB3, hFSixteen, hHTwelve, by omega⟩
  · intro hE8
    have heL3 : carry E (i + 3) = 0 := by omega
    have heB3 : backCarry E L (i + 3) = 0 := by omega
    have hFSeventeen : F (i + 2) = 17 := by omega
    have fp := boundary_large_ports F L (i + 2) hF hRoom (by omega)
    have hfL3 : carry F (i + 3) = 1 := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using fp.1
    have hfB2 : backCarry F L (i + 2) = 1 := fp.2
    have hfB3 : backCarry F L (i + 3) = 0 := by omega
    have hHFourteen : H (i + 2) = 14 := by omega
    have hp := boundary_large_ports H L (i + 2) hH hRoom (by omega)
    have hhL3 : carry H (i + 3) = 1 := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using hp.1
    have hhB2 : backCarry H L (i + 2) = 1 := hp.2
    have hhB3 : backCarry H L (i + 3) = 0 := by omega
    exact ⟨heB3, hfB3, hhB3, hFSeventeen, hHFourteen, by omega⟩
  · intro hE9
    have heB3 : backCarry E L (i + 3) = 0 := by omega
    have heL3 : carry E (i + 3) = 1 := by omega
    have hFNine : F (i + 2) = 9 := by omega
    have hfL3 : carry F (i + 3) = 0 := by omega
    have hfB3 : backCarry F L (i + 3) = 1 := by omega
    have hfB2 : backCarry F L (i + 2) = 1 := by omega
    have hHNine : H (i + 2) = 9 := by omega
    have hhL3 : carry H (i + 3) = 1 := by omega
    have hhB2 : backCarry H L (i + 2) = backCarry H L (i + 3) := by omega
    exact ⟨heB3, hfB3, hFNine, hHNine, by omega⟩

private theorem next_terminal_four_reflected_one
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 1 < L)
    (hCut : TripleLowCut E L i)
    (hFive : E i = 5) (hFour : E (i + 1) = 4) :
    backCarry E L (i + 2) = 1 := by
  let F := row1 E L
  let H := row2 E L
  have hF : Admissible L F := by
    simpa only [F, row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have e0 := boundary_small_ports E L i hLow.admissible (by omega) (by omega)
  have e1 := boundary_small_ports E L (i + 1) hLow.admissible hRoom (by omega)
  have eL0 : carry E i = 0 := hCut.1
  have eL1 : carry E (i + 1) = 0 := e0.1
  have eB0 : backCarry E L i = 0 := e0.2
  have eL2 : carry E (i + 2) = 0 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using e1.1
  have eB1 : backCarry E L (i + 1) = 0 := e1.2
  have eB2 := backCarry_bounded E L (i + 2) hLow.admissible.2.2.1
  by_contra hNot
  have heB2 : backCarry E L (i + 2) = 0 := by omega
  have ef0 := entry_ng_balance E F L i hLow.admissible (by omega)
    hLow.source_nongrowing (by intro k hk; rfl)
  have ef1 := entry_ng_balance E F L (i + 1) hLow.admissible hRoom
    hLow.source_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at ef1
  have hFTen : F i = 10 := by omega
  have hFEight : F (i + 1) = 8 := by omega
  have f0 := boundary_large_ports F L i hF (by omega) (by omega)
  have f1 := boundary_small_ports F L (i + 1) hF hRoom (by omega)
  have fL1 : carry F (i + 1) = 1 := f0.1
  have fL2 : carry F (i + 2) = 0 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using f1.1
  have fB1 : backCarry F L (i + 1) = 0 := f1.2
  have fh1 := entry_ng_balance F H L (i + 1) hF hRoom
    hLow.first_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at fh1
  have hBound : H (i + 1) ≤ 14 :=
    (next_terminal_point_bounds E L (i + 1) hLow hRoom).2
  omega

private theorem next_terminal_nine_after_small
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hRoom : i + 1 < L)
    (hSmall : E i ≤ 8) (hNine : E (i + 1) = 9) :
    backCarry E L (i + 1) = 1 ∧ backCarry E L (i + 2) = 1 := by
  let F := row1 E L
  have ep := boundary_small_ports E L i hLow.admissible (by omega) hSmall
  have eL1 : carry E (i + 1) = 0 := ep.1
  have eL2 : carry E (i + 2) = 0 := by
    have h : carry E (i + 2) = (E (i + 1) + carry E (i + 1)) / 10 := by rfl
    omega
  have eB1 := backCarry_bounded E L (i + 1) hLow.admissible.2.2.1
  have eB2 := backCarry_bounded E L (i + 2) hLow.admissible.2.2.1
  have eBack1 := entry_backward E L (i + 1) hLow.admissible hRoom
  simp only [Nat.add_assoc, Nat.reduceAdd] at eBack1
  have hEqual : backCarry E L (i + 1) = backCarry E L (i + 2) := by omega
  have ef1 := entry_ng_balance E F L (i + 1) hLow.admissible hRoom
    hLow.source_nongrowing (by intro k hk; rfl)
  simp only [Nat.add_assoc, Nat.reduceAdd] at ef1
  have hFBound : F (i + 1) ≤ 17 :=
    (next_terminal_point_bounds E L (i + 1) hLow hRoom).1
  have hOne : backCarry E L (i + 1) = 1 := by
    by_contra hNot
    have hZero : backCarry E L (i + 1) = 0 := by omega
    have hInnerZero : backCarry E L (i + 2) = 0 := by omega
    omega
  exact ⟨hOne, by omega⟩

/-- Correlated next-column restrictions in the surviving A4=10 arm.
The H reflected bit in the E5=9 alternative remains free. -/
def UpperTenNext (G E : Nat → Nat) (L : Nat) : Prop :=
  ((G 5 = 1 ∧ E 5 = 9) ∨
   (G 5 = 9 ∧ (E 5 = 7 ∨ E 5 = 8)) ∨
   (G 5 = 10 ∧ E 5 = 9)) ∧
  (E 5 = 7 →
    backCarry E L 6 = 1 ∧ row1 E L 5 = 16 ∧
    row2 E L 5 = 12 + backCarry (row1 E L) L 6 ∧
    row3 E L 5 = 5 + 2 * backCarry (row1 E L) L 6 +
      backCarry (row2 E L) L 6) ∧
  (E 5 = 8 →
    backCarry E L 6 = 0 ∧ backCarry (row1 E L) L 6 = 0 ∧
    backCarry (row2 E L) L 6 = 0 ∧
    row1 E L 5 = 17 ∧ row2 E L 5 = 14 ∧ row3 E L 5 = 9) ∧
  (E 5 = 9 →
    backCarry E L 6 = 0 ∧ backCarry (row1 E L) L 6 = 1 ∧
    row1 E L 5 = 9 ∧ row2 E L 5 = 9 ∧
    row3 E L 5 + 9 * backCarry (row2 E L) L 6 = 9)

/-- The distinct A4=11 arm keeps both emitted4/5 alternatives.
The nine endpoint has the true reflected E bits1/1 in either case. -/
def UpperElevenNext (A E : Nat → Nat) (L : Nat) : Prop :=
  1 ≤ A 5 ∧
  (E 4 = 4 →
    backCarry E L 5 = 1 ∧ (E 5 = 9 ∨ (13 ≤ E 5 ∧ E 5 ≤ 18))) ∧
  (E 4 = 5 → E 5 ≤ 9) ∧
  (E 5 = 9 → backCarry E L 5 = 1 ∧ backCarry E L 6 = 1)

private theorem next_boundary_prefix_ports
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0) :
    carry A 4 = 0 ∧ carry B 4 = 1 ∧ G 3 = 14 ∧
      carry G 4 = 1 ∧ backCarry G U 3 = 1 := by
  have hUV := hC.width
  have a3 := boundary_small_ports A V 3 hC.incoming_admissible (by omega) (by omega)
  have aL3 : carry A 3 = 1 := hIncoming.low
  have aL4 : carry A 4 = 0 := a3.1
  have aB3 : backCarry A V 3 = 0 := hIncoming.back
  have hA2 : A 2 = 9 := by simpa only [Nat.reduceSub] using hIncoming.previous
  have ab2 := entry_backward A V 2 hC.incoming_admissible (by omega)
  have aB2 : backCarry A V 2 = 0 := by omega
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab3 := entry_growing_balance A B V 3 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab3
  have hB3 : B 3 = 17 := by omega
  have b3 := boundary_large_ports B U 3 hC.outgoing.source_admissible
    (by omega) (by omega)
  have bL3 : carry B 3 = 0 := hNine.source_low
  have bB3 : backCarry B U 3 = 1 := hNine.source_back
  have bL4 : carry B 4 = 1 := b3.1
  have bg3 := entry_ng_balance B G U 3 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg3
  have hG3 : G 3 = 14 := by omega
  have g3 := boundary_large_ports G U 3 hC.outgoing.middle_admissible
    (by omega) (by omega)
  exact ⟨aL4, bL4, hG3, g3.1, g3.2⟩

private theorem next_ten_arm
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hA10 : A 4 = 10) (hBLow : carry B 5 = 0)
    (hBBack : backCarry B U 5 = 0) (hG17 : G 4 = 17)
    (hE3 : E 3 = 5) (hE13 : E 4 = 13)
    (hEBack : backCarry E (U + 1) 5 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) :
    UpperTenNext G E (U + 1) := by
  have hUV := hC.width
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have g4 := boundary_large_ports G U 4 hC.outgoing.middle_admissible
    (by omega) (by omega)
  have gL5 : carry G 5 = 1 := g4.1
  have gB4 : backCarry G U 4 = 1 := g4.2
  have eBack5 := entry_backward E (U + 1) 5 hC.final_low.admissible (by omega)
  have hE5bound : E 5 ≤ 9 := by omega
  have hG5bound := hC.outgoing.middle_admissible.2.2.1 5 (by omega)
  have gB5 := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB6 := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hGRows :
      (G 5 ≤ 1 ∧ E 5 = G 5 + 8) ∨
      (G 5 = 9 ∧ E 5 = 7 + backCarry G U 5) ∨
      (G 5 = 10 ∧ E 5 = 9) := by
    by_cases hSmall : G 5 ≤ 8
    · have gp := boundary_small_ports G U 5 hC.outgoing.middle_admissible (by omega) hSmall
      have gL6 : carry G 6 = 0 := gp.1
      have gB5zero : backCarry G U 5 = 0 := gp.2
      exact Or.inl ⟨by omega, by omega⟩
    · by_cases hNine : G 5 = 9
      · have gL6 : carry G 6 = 1 := by omega
        exact Or.inr (Or.inl ⟨hNine, by omega⟩)
      · have hLarge : 10 ≤ G 5 := by omega
        have gp := boundary_large_ports G U 5 hC.outgoing.middle_admissible (by omega) hLarge
        have gL6 : carry G 6 = 1 := gp.1
        have gB5one : backCarry G U 5 = 1 := gp.2
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have bB6 := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have hB5bound : B 5 ≤ 9 := by omega
  have bL6 : carry B 6 = 0 := by
    have h : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
    omega
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have aB5 := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aB6 := backCarry_bounded A V 6 hC.incoming_admissible.2.2.1
  have aL6bound := carry_bounded A V hC.incoming_admissible.2.2.1 6 (by omega)
  have aL6eq : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
  have aBack5 := entry_backward A V 5 hC.incoming_admissible hRoom
  have hGNotZero : G 5 ≠ 0 := by
    intro hZero
    have hBZero : B 5 = 0 := by omega
    have hBInnerZero : backCarry B U 6 = 0 := by omega
    have hAL6 : carry A 6 = 1 := by omega
    have hANine : A 5 = 9 := by omega
    have hAB5 : backCarry A V 5 = 0 := by omega
    have hAB6 : backCarry A V 6 = 0 := by omega
    have hBadCut :
        Direct196Nongrowth.KFourGrowingNineLowObstruction.GrowingNineLowCut A B V 6 := {
      previous := by simpa only [Nat.reduceSub] using hANine
      q_low := hAL6
      q_back := hAB6
      z_low := bL6
      z_back := by simpa only [hUV] using hBInnerZero
    }
    have hBAdm : Admissible (V + 1) B := by
      simpa only [hUV] using hC.outgoing.source_admissible
    exact Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible
      A B V 6 hC.incoming_admissible hBAdm hC.incoming_growing hMap
      (by decide) (by omega) hBadCut
  have hRows :
      (G 5 = 1 ∧ E 5 = 9) ∨
      (G 5 = 9 ∧ (E 5 = 7 ∨ E 5 = 8)) ∨
      (G 5 = 10 ∧ E 5 = 9) := by
    rcases hGRows with hSmall | hNine | hTen
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨hNine.1, by omega⟩)
    · exact Or.inr (Or.inr hTen)
  have hSeven : E 5 = 7 → backCarry E (U + 1) 6 = 1 := by
    intro hE7
    have hG9 : G 5 = 9 := by rcases hRows with h | h | h <;> omega
    have hGB5 : backCarry G U 5 = 0 := by
      rcases hGRows with h | h | h <;> omega
    have gBack5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
    have hGB6 : backCarry G U 6 = 0 := by omega
    have hGL6 : carry G 6 = 1 := by omega
    have ep := boundary_small_ports E (U + 1) 5 hC.final_low.admissible
      (by omega) (by omega)
    have hEL6 : carry E 6 = 0 := ep.1
    have eB6 := backCarry_bounded E (U + 1) 6 hC.final_low.admissible.2.2.1
    by_contra hNot
    have hEB6 : backCarry E (U + 1) 6 = 0 := by omega
    have hBadCut :
        Direct196Nongrowth.KFourGrowingNineLowObstruction.GrowingNineLowCut G E U 6 := {
      previous := by simpa only [Nat.reduceSub] using hG9
      q_low := hGL6
      q_back := hGB6
      z_low := hEL6
      z_back := hEB6
    }
    exact Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible
      G E U 6 hC.outgoing.middle_admissible hC.final_low.admissible
      hC.outgoing.middle_growing hC.outgoing.middle_columns
      (by decide) (by omega) hBadCut
  have hTerminal := next_terminal_thirteen_outcomes E (U + 1) 3
    hC.final_low (by omega) hTriple hE3 hE13
    (by simpa only [Nat.reduceAdd] using hSeven)
  refine ⟨hRows, ?_⟩
  simpa only [Nat.reduceAdd] using hTerminal

private theorem next_y_fifteen_positive
    (Y A : Nat → Nat) (L : Nat)
    (hY : Admissible L Y) (hNG : carry Y L = 0)
    (hMap : ∀ i, i < L → nextColumns Y L i = A i)
    (hRoom : 5 < L) (hY15 : Y 4 = 15)
    (hYBack : backCarry Y L 5 = 0) : 1 ≤ A 5 := by
  have yp := boundary_large_ports Y L 4 hY (by omega) (by omega)
  have yL5 : carry Y 5 = 1 := yp.1
  have yBack5 := entry_backward Y L 5 hY hRoom
  have yB6 := backCarry_bounded Y L 6 hY.2.2.1
  have hY5 : Y 5 ≤ 9 := by omega
  have yL6eq : carry Y 6 = (Y 5 + carry Y 5) / 10 := by rfl
  have ya5 := entry_ng_balance Y A L 5 hY hRoom hNG hMap
  simp only [Nat.reduceAdd] at ya5
  by_cases hSmall : Y 5 ≤ 8
  · have yL6 : carry Y 6 = 0 := by omega
    omega
  · have hYNine : Y 5 = 9 := by omega
    have yB6zero : backCarry Y L 6 = 0 := by omega
    have yL6 : carry Y 6 = 1 := by omega
    omega

private theorem next_eleven_arm
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hA11 : A 4 = 11) (hAPositive : 1 ≤ A 5)
    (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hBLow : carry B 4 = 1) (hBBack : backCarry B U 4 = 0)
    (hG3 : G 3 = 14) (hGLow : carry G 4 = 1)
    (hGBack : backCarry G U 3 = 1)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4 ∨ E 4 = 5)
    (hTriple : TripleLowCut E (U + 1) 3) :
    UpperElevenNext A E (U + 1) := by
  have hUV := hC.width
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have bL5 : carry B 5 = 1 := by
    have h : carry B 5 = (B 4 + carry B 4) / 10 := by rfl
    omega
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  have bB5 := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have bB6 := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have hBB5 : backCarry B U 5 = 0 := by omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have hB5bound : B 5 ≤ 9 := by omega
  have bL6eq : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have aB5 := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aL6bound := carry_bounded A V hC.incoming_admissible.2.2.1 6 (by omega)
  have aL6eq : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
  have hB5positive : 1 ≤ B 5 := by
    by_contra hNot
    have hZero : B 5 = 0 := by omega
    have hAL6 : carry A 6 = 1 := by omega
    omega
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hG5lower : 3 ≤ G 5 := by
    by_cases hSmall : B 5 ≤ 8
    · have bL6 : carry B 6 = 0 := by omega
      omega
    · have hBNine : B 5 = 9 := by omega
      have bB6zero : backCarry B U 6 = 0 := by omega
      have bL6 : carry B 6 = 1 := by omega
      omega
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have gB5 := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB6 := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  have hGEqual : backCarry G U 4 = backCarry G U 5 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have hG5bound := hC.outgoing.middle_admissible.2.2.1 5 (by omega)
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4 ge5
  refine ⟨hAPositive, ?_, ?_, ?_⟩
  · intro hFour
    have hEB5 : backCarry E (U + 1) 5 = 1 := by
      have h := next_terminal_four_reflected_one E (U + 1) 3
        hC.final_low (by omega) hTriple hE3 hFour
      simpa only [Nat.reduceAdd] using h
    have hGB4 : backCarry G U 4 = 0 := by omega
    have hGB5 : backCarry G U 5 = 0 := by omega
    have hG5small : G 5 ≤ 9 := by omega
    refine ⟨hEB5, ?_⟩
    by_cases hSmall : G 5 ≤ 8
    · have gL6 : carry G 6 = 0 := by omega
      exact Or.inr ⟨by omega, by omega⟩
    · have hGNine : G 5 = 9 := by omega
      have gL6 : carry G 6 = 1 := by omega
      exact Or.inl (by omega)
  · intro hFive
    have hGB4 : backCarry G U 4 = 1 := by omega
    have hGB5 : backCarry G U 5 = 1 := by omega
    have hG5large : 9 ≤ G 5 := by omega
    have gL6 : carry G 6 = 1 := by omega
    omega
  · intro hNine
    have hSmall : E 4 ≤ 8 := by rcases hE4 with h | h <;> omega
    have h := next_terminal_nine_after_small E (U + 1) 4
      hC.final_low (by omega) hSmall hNine
    simpa only [Nat.reduceAdd] using h

/-- Reuse the complete preceding boundary profile on the SAME rows.
The result carries the genuine next terminal equations in both surviving
arms; it does not claim either complete arm impossible. -/
theorem zero_third_upper_boundary_next_terminal
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE5 : E 3 = 5)
    (hProfile : (Q 4 = 1 ∨ Q 4 = 10) ∧ Z 4 = 7 ∧
      ((Y 4 = 14 ∧ A 4 = 10 ∧ B 4 = 8 ∧ G 4 = 17 ∧ E 4 = 13 ∧
        backCarry Z (K + 1) 5 = 0 ∧ backCarry Y (K + 1) 5 = 1 ∧
        backCarry E (U + 1) 5 = 0) ∨
       (Y 4 = 15 ∧ A 4 = 11 ∧ B 4 = 9 ∧ G 4 = 9 ∧ (E 4 = 4 ∨ E 4 = 5) ∧
        backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 0))) :
    (A 4 = 10 → UpperTenNext G E (U + 1)) ∧
    (A 4 = 11 → UpperElevenNext A E (U + 1)) := by

  have hUV := hC.width
  have hRoom : 5 < V := by omega
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC hRoom hIncoming hNine hA7 hBBack
  have bL4 : carry B 4 = 1 := hPorts.2.1
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro hA10
    rcases hProfile.2.2 with hTen | hEleven
    · obtain ⟨_hY14, _hA10, hB8, hG17, hE13, _hZB5, _hYB5, hEB5⟩ := hTen
      have bp := boundary_small_ports B U 4 hC.outgoing.source_admissible
        (by omega) (by omega)
      have bL5 : carry B 5 = 0 := bp.1
      have bg4 := entry_ng_balance B G U 4 hC.outgoing.source_admissible
        (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
      simp only [Nat.reduceAdd] at bg4
      have bB5 : backCarry B U 5 = 0 := by omega
      exact next_ten_arm A B G E V U hC hRoom hA10 bL5 bB5
        hG17 hE5 hE13 hEB5 hTriple
    · have hA11 := hEleven.2.1
      omega
  · intro hA11
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · obtain ⟨hY15, _hA11, hB9, hG9, hE4, _hZB5, hYB5⟩ := hEleven
      have hAPositive := next_y_fifteen_positive Y A (K + 1)
        hRows.y_admissible hRows.y_nongrowth hRows.ya_columns
        (by omega) hY15 hYB5
      exact next_eleven_arm A B G E V U hC hRoom hA11 hAPositive
        hB9 hG9 bL4 hBBack hG3 gL4 gB3 hE5 hE4 hTriple

/-- The unchanged original29 caller keeps the entire prior result first.
The next restrictions consume its exact SAME boundary profile; neither
independent witnesses nor a new ordering or room premise are introduced. -/
theorem same_supplied_zero_third_next_terminal
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1))) := by
  have hOld := same_supplied_zero_third_final_low_boundary
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero j k hTail hj hA7 hQ15
  subst j
  have hProfile := hOld.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, hBalance, _hEmission, hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hE5 : columnSum e L 3 = 5 := by
    rw [hA7, hBBack] at hBalance
    omega
  exact zero_third_upper_boundary_next_terminal
    (columnSum v J) (columnSum w K) (columnSum z R)
    (columnSum y M) (columnSum x V) (columnSum b U)
    (columnSum g W) (columnSum e L) K V U
    hRows hC hVK (by omega) hIncoming hNine hA7 hBBack hTriple hE5 hProfile

#print axioms same_supplied_zero_third_next_terminal
#print axioms UpperTenNext
#print axioms UpperElevenNext
/-- In the E 5 = 8 subcase, the SAME first-high cut supplies the
strict column-6 room. No new room or ordering premise is introduced.
Both Q 4 orientations are outside this downstream implication. -/
theorem zero_third_eight_next_nine
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hA10 : A 4 = 10) (hB8 : B 4 = 8) (hG17 : G 4 = 17)
    (hBLow : carry B 4 = 1)
    (hNext : UpperTenNext G E (U + 1)) (hE8 : E 5 = 8) :
    10 ≤ K ∧ 6 < V ∧ B 5 = 4 ∧ (A 5 = 3 ∨ A 5 = 12) ∧
      carry B 6 = 0 ∧ backCarry B U 6 = 1 ∧
      carry G 6 = 1 ∧ backCarry G U 6 = 1 ∧
      B 6 = 9 ∧ G 6 = 9 ∧ E 6 = 0 ∧
      row1 E (U + 1) 6 = backCarry E (U + 1) 7 ∧
      row2 E (U + 1) 6 =
        1 + 2 * backCarry E (U + 1) 7 + backCarry (row1 E (U + 1)) (U + 1) 7 ∧
      row3 E (U + 1) 6 =
        3 + 4 * backCarry E (U + 1) 7 +
          2 * backCarry (row1 E (U + 1)) (U + 1) 7 +
          backCarry (row2 E (U + 1)) (U + 1) 7 ∧
      4 * backCarry E (U + 1) 7 +
        2 * backCarry (row1 E (U + 1)) (U + 1) 7 +
        backCarry (row2 E (U + 1)) (U + 1) 7 ≤ 6 ∧
      NineCut B G U 7 ∧ TripleLowCut E (U + 1) 7 := by
  have hHalf := hFirst.half
  have hK : 9 ≤ K := by omega
  have hRoom : 6 < V := by omega
  have hUV := hC.width
  have hG9 : G 5 = 9 := by
    rcases hNext.1 with h | h | h <;> omega
  have b4 := boundary_small_ports B U 4 hC.outgoing.source_admissible
    (by omega) (by omega)
  have bL5 : carry B 5 = 0 := b4.1
  have bB4 : backCarry B U 4 = 0 := b4.2
  have bg4 := entry_ng_balance B G U 4 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg4
  have bB5 : backCarry B U 5 = 0 := by omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have bB6bound := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have hB5bound : B 5 ≤ 9 := by omega
  have bL6 : carry B 6 = 0 := by
    have h : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
    omega
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hB5 : B 5 = 4 := by omega
  have bB6 : backCarry B U 6 = 1 := by omega
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have aL6bound := carry_bounded A V hC.incoming_admissible.2.2.1 6 (by omega)
  have aB5bound := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have hA5 : A 5 = 3 ∨ A 5 = 12 := by
    by_cases hZero : carry A 6 = 0
    · have hs : A 5 ≤ 8 := by omega
      have hp := boundary_small_ports A V 5 hC.incoming_admissible (by omega) hs
      exact Or.inl (by have hb := hp.2; omega)
    · have hOne : carry A 6 = 1 := by omega
      have hs : 10 ≤ A 5 := by omega
      have hp := boundary_large_ports A V 5 hC.incoming_admissible (by omega) hs
      exact Or.inr (by have hb := hp.2; omega)
  have g4 := boundary_large_ports G U 4 hC.outgoing.middle_admissible
    (by omega) (by omega)
  have gL5 : carry G 5 = 1 := g4.1
  have gB4 : backCarry G U 4 = 1 := g4.2
  have gL6 : carry G 6 = 1 := by
    have h : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
    omega
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have gB5 : backCarry G U 5 = 1 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have gB6 : backCarry G U 6 = 1 := by omega
  have ab6 := entry_growing_balance A B V 6 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab6
  have a6bound := hC.incoming_admissible.2.2.1 6 hRoom
  have aB6bound := backCarry_bounded A V 6 hC.incoming_admissible.2.2.1
  have aL7eq : carry A 7 = (A 6 + carry A 6) / 10 := by rfl
  have hB6bound : B 6 ≤ 13 := by
    rcases hA5 with hThree | hTwelve
    · have a5 := boundary_small_ports A V 5 hC.incoming_admissible
        (by omega) (by omega)
      have aL6 : carry A 6 = 0 := a5.1
      have aB5 : backCarry A V 5 = 0 := a5.2
      by_cases hs : A 6 ≤ 9
      · have aL7 : carry A 7 = 0 := by omega
        omega
      · have aL7 : carry A 7 = 1 := by omega
        omega
    · have a5 := boundary_large_ports A V 5 hC.incoming_admissible
        (by omega) (by omega)
      have aL6 : carry A 6 = 1 := a5.1
      have aB5 : backCarry A V 5 = 1 := a5.2
      by_cases hs : A 6 ≤ 8
      · have aL7 : carry A 7 = 0 := by omega
        omega
      · have aL7 : carry A 7 = 1 := by omega
        omega
  have bb6 := entry_backward B U 6 hC.outgoing.source_admissible (by omega)
  have bB7bound := backCarry_bounded B U 7 hC.outgoing.source_admissible.2.2.1
  have hB6lower : 9 ≤ B 6 := by omega
  have gb6 := entry_backward G U 6 hC.outgoing.middle_admissible (by omega)
  have gB7bound := backCarry_bounded G U 7 hC.outgoing.middle_admissible.2.2.1
  have hG6lower : 9 ≤ G 6 := by omega
  have bg6 := entry_ng_balance B G U 6 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg6
  have bL7eq : carry B 7 = (B 6 + carry B 6) / 10 := by rfl
  have hB6 : B 6 = 9 := by
    by_contra hn
    have hLarge : 10 ≤ B 6 := by omega
    have bL7 : carry B 7 = 1 := by omega
    omega
  have bL7 : carry B 7 = 0 := by omega
  have hG6 : G 6 = 9 := by omega
  have gL7 : carry G 7 = 1 := by
    have h : carry G 7 = (G 6 + carry G 6) / 10 := by rfl
    omega
  have ge6 := entry_growing_balance G E U 6 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge6
  have hE6 : E 6 = 0 := by omega
  have hEight := hNext.2.2.1 hE8
  have eB6 : backCarry E (U + 1) 6 = 0 := hEight.1
  have fB6 : backCarry (row1 E (U + 1)) (U + 1) 6 = 0 := hEight.2.1
  have hB6zero : backCarry (row2 E (U + 1)) (U + 1) 6 = 0 := hEight.2.2.1
  have hF5 : row1 E (U + 1) 5 = 17 := hEight.2.2.2.1
  have hH5 : row2 E (U + 1) 5 = 14 := hEight.2.2.2.2.1
  have haF : Admissible (U + 1) (row1 E (U + 1)) := by
    simpa only [row1, nextWidth, hC.final_low.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E (U + 1) hC.final_low.admissible
  have haH : Admissible (U + 1) (row2 E (U + 1)) := by
    simpa only [row2, nextWidth, hC.final_low.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E (U + 1)) (U + 1) haF
  have ep5 := boundary_small_ports E (U + 1) 5 hC.final_low.admissible
    (by omega) (by omega)
  have eL6 : carry E 6 = 0 := ep5.1
  have ep6 := boundary_small_ports E (U + 1) 6 hC.final_low.admissible
    (by omega) (by omega)
  have eL7 : carry E 7 = 0 := ep6.1
  have fp5 := boundary_large_ports (row1 E (U + 1)) (U + 1) 5 haF
    (by omega) (by omega)
  have fL6 : carry (row1 E (U + 1)) 6 = 1 := fp5.1
  have hp5 := boundary_large_ports (row2 E (U + 1)) (U + 1) 5 haH
    (by omega) (by omega)
  have hL6 : carry (row2 E (U + 1)) 6 = 1 := hp5.1
  have ef6 := entry_ng_balance E (row1 E (U + 1)) (U + 1) 6
    hC.final_low.admissible (by omega) hC.final_low.source_nongrowing
    (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef6
  have hF6 : row1 E (U + 1) 6 = backCarry E (U + 1) 7 := by omega
  have eB7 := backCarry_bounded E (U + 1) 7 hC.final_low.admissible.2.2.1
  have fB7 := backCarry_bounded (row1 E (U + 1)) (U + 1) 7 haF.2.2.1
  have hB7 := backCarry_bounded (row2 E (U + 1)) (U + 1) 7 haH.2.2.1
  have fp6 := boundary_small_ports (row1 E (U + 1)) (U + 1) 6 haF
    (by omega) (by omega)
  have fL7 : carry (row1 E (U + 1)) 7 = 0 := fp6.1
  have fh6 := entry_ng_balance (row1 E (U + 1)) (row2 E (U + 1)) (U + 1) 6
    haF (by omega) hC.final_low.first_nongrowing
    (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh6
  have hH6 : row2 E (U + 1) 6 =
      1 + 2 * backCarry E (U + 1) 7 +
        backCarry (row1 E (U + 1)) (U + 1) 7 := by omega
  have hp6 := boundary_small_ports (row2 E (U + 1)) (U + 1) 6 haH
    (by omega) (by omega)
  have hL7 : carry (row2 E (U + 1)) 7 = 0 := hp6.1
  have hd6 := entry_ng_balance (row2 E (U + 1)) (row3 E (U + 1)) (U + 1) 6
    haH (by omega) hC.final_low.second_nongrowing
    (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at hd6
  have hD6 : row3 E (U + 1) 6 =
      3 + 4 * backCarry E (U + 1) 7 +
        2 * backCarry (row1 E (U + 1)) (U + 1) 7 +
        backCarry (row2 E (U + 1)) (U + 1) 7 := by omega
  have hDLow := hC.final_low.whole_low 6 (by omega)
  have hBits : 4 * backCarry E (U + 1) 7 +
      2 * backCarry (row1 E (U + 1)) (U + 1) 7 +
      backCarry (row2 E (U + 1)) (U + 1) 7 ≤ 6 := by omega
  have bB7 : backCarry B U 7 = 1 := by omega
  have gB7 : backCarry G U 7 = 1 := by omega
  have hNine7 : NineCut B G U 7 := {
    source_low := bL7
    source_back := bB7
    middle_low := gL7
    middle_back := gB7
    previous_middle := by simpa only [Nat.reduceSub] using hG6
  }
  have hTriple7 : TripleLowCut E (U + 1) 7 := ⟨eL7, fL7, hL7⟩
  have hK10 : 10 ≤ K := by
    by_contra hn
    have hK9 : K = 9 := by omega
    have hEU : U + 1 = 12 := by omega
    have hReflect := hC.final_low.admissible.2.2.2.1 6 (by omega)
    have hE65 : E 6 = E 5 := by
      simpa only [hEU, Nat.reduceSub] using hReflect
    omega
  exact ⟨hK10, hRoom, hB5, hA5, bL6, bB6, gL6, gB6, hB6, hG6, hE6,
    hF6, hH6, hD6, hBits, hNine7, hTriple7⟩

theorem same_supplied_zero_third_eight_next_nine
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7) := by
  have hOld := same_supplied_zero_third_next_terminal
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA10 hE8
  have hBoundary := hOld.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hOld.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hNext := (hOld.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15).1 hA10
  have hBG : columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 := by
    rcases hProfile.2.2 with hTen | hEleven
    · exact ⟨hTen.2.2.1, hTen.2.2.2.1⟩
    · have hA11 := hEleven.2.1
      omega
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  have hHalf := hFirst4.half
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, _hBalance, _hEmission, _hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hPorts := next_boundary_prefix_ports
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U
    hC (by omega) hIncoming hNine hA7 hBBack
  exact zero_third_eight_next_nine (columnSum v J)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U hFirst4 hVK hC hA10 hBG.1 hBG.2 hPorts.2.1 hNext hE8

/-- The complete final-low column excludes the16 continuation after
the retained5,4 prefix. All reflected F/H bits remain arbitrary. -/
private theorem terminal_five_four_not_sixteen
    (E : Nat → Nat) (L : Nat)
    (hLow : LowWordContext E L) (hRoom : 5 < L)
    (hTriple : TripleLowCut E L 3)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4) (hE5 : E 5 = 16) : False := by
  have haF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have eL3 : carry E 3 = 0 := hTriple.1
  have ep3 := boundary_small_ports E L 3 hLow.admissible (by omega) (by omega)
  have eL4 : carry E 4 = 0 := ep3.1
  have eB3 : backCarry E L 3 = 0 := ep3.2
  have ep4 := boundary_small_ports E L 4 hLow.admissible (by omega) (by omega)
  have eL5 : carry E 5 = 0 := ep4.1
  have eB4 : backCarry E L 4 = 0 := ep4.2
  have ep5 := boundary_large_ports E L 5 hLow.admissible hRoom (by omega)
  have eL6 : carry E 6 = 1 := ep5.1
  have eB5 : backCarry E L 5 = 1 := ep5.2
  have eB6 := backCarry_bounded E L 6 hLow.admissible.2.2.1
  have ef3 := entry_ng_balance E (row1 E L) L 3 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef4 := entry_ng_balance E (row1 E L) L 4 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef5 := entry_ng_balance E (row1 E L) L 5 hLow.admissible
    hRoom hLow.source_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef3 ef4 ef5
  have hF3 : row1 E L 3 = 10 := by omega
  have hF4 : row1 E L 4 = 9 := by omega
  have hF5 : row1 E L 5 = 12 + backCarry E L 6 := by omega
  have fp3 := boundary_large_ports (row1 E L) L 3 haF (by omega) (by omega)
  have fL4 : carry (row1 E L) 4 = 1 := fp3.1
  have fL5 : carry (row1 E L) 5 = 1 := by
    have h : carry (row1 E L) 5 =
        (row1 E L 4 + carry (row1 E L) 4) / 10 := by rfl
    omega
  have fp5 := boundary_large_ports (row1 E L) L 5 haF hRoom (by omega)
  have fL6 : carry (row1 E L) 6 = 1 := fp5.1
  have fB5 : backCarry (row1 E L) L 5 = 1 := fp5.2
  have fb4 := entry_backward (row1 E L) L 4 haF (by omega)
  have fB4 : backCarry (row1 E L) L 4 = 1 := by omega
  have fB6 := backCarry_bounded (row1 E L) L 6 haF.2.2.1
  have fh4 := entry_ng_balance (row1 E L) (row2 E L) L 4 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh5 := entry_ng_balance (row1 E L) (row2 E L) L 5 haF
    hRoom hLow.first_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh4 fh5
  have hH4 : row2 E L 4 = 0 := by omega
  have hp4 := boundary_small_ports (row2 E L) L 4 haH (by omega) (by omega)
  have hL5 : carry (row2 E L) 5 = 0 := hp4.1
  have hH5 : row2 E L 5 =
      5 + 2 * backCarry E L 6 + backCarry (row1 E L) L 6 := by omega
  have hp5 := boundary_small_ports (row2 E L) L 5 haH hRoom (by omega)
  have hL6 : carry (row2 E L) 6 = 0 := hp5.1
  have hB5 : backCarry (row2 E L) L 5 = 0 := hp5.2
  have hd5 := entry_ng_balance (row2 E L) (row3 E L) L 5 haH
    hRoom hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at hd5
  have hDLow := hLow.whole_low 5 hRoom
  omega

/-- In the SAME second boundary arm, the13 emission would create
the already-forbidden growing A-nine low cut. -/
private theorem eleven_four_not_thirteen
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 5 < V)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 13) : False := by
  have hUV := hC.width
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC hRoom hIncoming hNine hA7 hBBack
  have bL4 : carry B 4 = 1 := hPorts.2.1
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  have bL5 : carry B 5 = 1 := by
    have h : carry B 5 = (B 4 + carry B 4) / 10 := by rfl
    omega
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  have bB5bound := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have bB5 : backCarry B U 5 = 0 := by omega
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have gB4 : backCarry G U 4 = 0 := by omega
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  have gB5bound := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB5 : backCarry G U 5 = 0 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have hG5small : G 5 ≤ 9 := by omega
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hG5 : G 5 = 3 := by
    by_cases hn : G 5 = 9
    · have gl : carry G 6 = 1 := by omega
      omega
    · have gl : carry G 6 = 0 := by omega
      omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have bB6bound := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have hB5small : B 5 ≤ 9 := by omega
  have bL6eq : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hB5 : B 5 = 1 := by
    by_cases hn : B 5 = 9
    · have bl : carry B 6 = 1 := by omega
      omega
    · have bl : carry B 6 = 0 := by omega
      omega
  have bL6 : carry B 6 = 0 := by omega
  have bB6 : backCarry B U 6 = 0 := by omega
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have hMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have aL6bound := carry_bounded A V hC.incoming_admissible.2.2.1 6 (by omega)
  have aB5bound := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aL6eq : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
  have aL6 : carry A 6 = 1 := by omega
  have hA5 : A 5 = 9 := by omega
  have aB5 : backCarry A V 5 = 0 := by omega
  have aback5 := entry_backward A V 5 hC.incoming_admissible hRoom
  have aB6bound := backCarry_bounded A V 6 hC.incoming_admissible.2.2.1
  have aB6 : backCarry A V 6 = 0 := by omega
  have hBad :
      Direct196Nongrowth.KFourGrowingNineLowObstruction.GrowingNineLowCut A B V 6 := {
    previous := by simpa only [Nat.reduceSub] using hA5
    q_low := aL6
    q_back := aB6
    z_low := bL6
    z_back := by simpa only [hUV] using bB6
  }
  have hBAdm : Admissible (V + 1) B := by
    simpa only [hUV] using hC.outgoing.source_admissible
  exact Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible
    A B V 6 hC.incoming_admissible hBAdm hC.incoming_growing hMap
    (by decide) (by omega) hBad

/-- The E4=4 subcase of the second surviving boundary arm cannot
emit13 or16 next. The first exclusion reuses the admitted low-cut
provider; the second uses the complete retained final-low equation. -/
theorem zero_third_eleven_four_restriction
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE3 : E 3 = 5)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) :
    E 5 ≠ 13 ∧ E 5 ≠ 16 := by
  have hHalf := hFirst.half
  have hUV := hC.width
  constructor
  · intro hE13
    exact eleven_four_not_thirteen A B G E V U hC (by omega)
      hIncoming hNine hA7 hBBack hA11 hB9 hG9 hE4 hE13
  · intro hE16
    exact terminal_five_four_not_sixteen E (U + 1)
      hC.final_low (by omega) hTriple hE3 hE4 hE16

theorem same_supplied_zero_third_eleven_four_restriction
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16) := by
  have hOld := same_supplied_zero_third_eight_next_nine
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4
  have hBoundary := hOld.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hOld.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hBG : columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.2.2.1, hEleven.2.2.2.1⟩
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, hBalance, _hEmission, hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hE3 : columnSum e L 3 = 5 := by
    rw [hA7, hBBack] at hBalance
    omega
  exact zero_third_eleven_four_restriction
    (columnSum v J) (columnSum x V) (columnSum b U)
    (columnSum g W) (columnSum e L) K V U
    hFirst4 hVK hC hIncoming hNine hA7 hBBack hTriple hE3
    hA11 hBG.1 hBG.2 hE4

/-- A bound from the two retained Q4 orientations, with the genuine
growing Q→Z ports. The eighteen alternative leaves its inner bit free. -/
private theorem retained_q_four_next_bound
    (Q Z : Nat → Nat) (K : Nat)
    (hQ : Admissible K Q) (hGrow : carry Q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns Q K i = Z i)
    (hRoom : 5 < K) (hQ4 : Q 4 = 1 ∨ Q 4 = 10) :
    Z 5 ≤ 11 ∧
      (Z 5 = 11 → Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 1) ∧
      (Z 5 = 10 →
        (Q 4 = 1 ∧ Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
        (Q 5 = 18 ∧ carry Q 6 = 1)) := by
  have hShift : Q 4 + carry Q 5 = 1 + 10 * backCarry Q K 4 := by
    rcases hQ4 with hOne | hTen
    · have hp := boundary_small_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have hEq := entry_growing_balance Q Z K 5 hQ
    (by decide) hRoom hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at hEq
  have hBalance : Z 5 + 10 * carry Q 6 =
      Q 5 + 1 + backCarry Q K 5 := by omega
  have hQ5bound := hQ.2.2.1 5 hRoom
  have qB5bound := backCarry_bounded Q K 5 hQ.2.2.1
  have qB6bound := backCarry_bounded Q K 6 hQ.2.2.1
  have qL5bound := carry_bounded Q K hQ.2.2.1 5 (by omega)
  have qL6eq : carry Q 6 = (Q 5 + carry Q 5) / 10 := by rfl
  have qb5 := entry_backward Q K 5 hQ hRoom
  have hBound : Z 5 ≤ 11 := by
    by_cases hs : Q 5 ≤ 8
    · have hp := boundary_small_ports Q K 5 hQ hRoom hs
      have hl := hp.1
      have hb := hp.2
      omega
    · by_cases hn : Q 5 = 9
      · omega
      · have hp := boundary_large_ports Q K 5 hQ hRoom (by omega)
        have hl := hp.1
        have hb := hp.2
        omega
  refine ⟨hBound, ?_, ?_⟩
  · intro hEleven
    have hNine : Q 5 = 9 := by
      by_cases hs : Q 5 ≤ 8
      · have hp := boundary_small_ports Q K 5 hQ hRoom hs
        have hl := hp.1
        have hb := hp.2
        omega
      · by_contra hn
        have hp := boundary_large_ports Q K 5 hQ hRoom (by omega)
        have hl := hp.1
        have hb := hp.2
        omega
    exact ⟨hNine, by omega, by omega⟩
  · intro hTen
    by_cases hn : Q 5 = 9
    · have qL6 : carry Q 6 = 0 := by omega
      have qB6 : backCarry Q K 6 = 0 := by omega
      have qL5 : carry Q 5 = 0 := by omega
      have hFour : Q 4 = 1 := by
        rcases hQ4 with hOne | hOther
        · exact hOne
        · have hp := boundary_large_ports Q K 4 hQ (by omega) (by omega)
          have hl := hp.1
          omega
      exact Or.inl ⟨hFour, hn, qL6, qB6⟩
    · have hLarge : 10 ≤ Q 5 := by
        by_contra hNot
        have hs : Q 5 ≤ 8 := by omega
        have hp := boundary_small_ports Q K 5 hQ hRoom hs
        have hl := hp.1
        have hb := hp.2
        omega
      have hp := boundary_large_ports Q K 5 hQ hRoom hLarge
      have hl := hp.1
      have hb := hp.2
      exact Or.inr ⟨by omega, hl⟩

/-- The SAME growing Q→Z edge excludes the B5=9 allocation in
the second arm's E4=4,E5=9 continuation. Both Q4 orientations are
retained; the surviving Q5=18 alternative leaves its inner bit free. -/
theorem zero_third_eleven_nine_ancestry
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 9) :
    A 5 = 2 ∧ B 5 = 4 ∧ G 5 = 9 ∧ Y 5 = 0 ∧ Z 5 = 10 ∧
      carry A 6 = 0 ∧ backCarry A V 5 = 0 ∧
      carry B 6 = 0 ∧ backCarry B U 6 = 0 ∧
      carry G 6 = 1 ∧ backCarry G U 6 = 0 ∧
      carry Y 6 = 0 ∧ backCarry Y (K + 1) 6 = 1 ∧
      carry Z 6 = 1 ∧ backCarry Z (K + 1) 6 = 0 ∧
      ((Q 4 = 1 ∧ Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
       (Q 5 = 18 ∧ carry Q 6 = 1)) := by
  have hHalf := hFirst.half
  have hK : 9 ≤ K := by omega
  have hUV := hC.width
  have hRoom : 5 < V := by omega
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC hRoom hIncoming hNine hA7 hBBack
  have bL4 : carry B 4 = 1 := hPorts.2.1
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  have bL5 : carry B 5 = 1 := by
    have h : carry B 5 = (B 4 + carry B 4) / 10 := by rfl
    omega
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  have bB5bound := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have bB5 : backCarry B U 5 = 0 := by omega
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have gB4 : backCarry G U 4 = 0 := by omega
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  have gB5bound := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB5 : backCarry G U 5 = 0 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have hG5small : G 5 ≤ 9 := by omega
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hG5 : G 5 = 9 := by
    by_contra hn
    have gl : carry G 6 = 0 := by omega
    omega
  have gL6 : carry G 6 = 1 := by omega
  have gB6 : backCarry G U 6 = 0 := by omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have bB6bound := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have hB5small : B 5 ≤ 9 := by omega
  have bL6eq : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hBCases : B 5 = 4 ∨ B 5 = 9 := by
    by_cases hn : B 5 = 9
    · exact Or.inr hn
    · have bl : carry B 6 = 0 := by omega
      exact Or.inl (by omega)
  have bB6 : backCarry B U 6 = 0 := by
    rcases hBCases with hFour | hNine
    · have bl : carry B 6 = 0 := by omega
      omega
    · omega
  have hQBound := retained_q_four_next_bound Q Z K hRows.w_admissible
    hRows.w_growth hRows.wz_columns (by omega) hQ4
  have hZ5upper : Z 5 ≤ 11 := hQBound.1
  have z4 := boundary_small_ports Z (K + 1) 4 hRows.z_admissible
    (by omega) (by omega)
  have zL5 : carry Z 5 = 0 := z4.1
  have zb5 := entry_backward Z (K + 1) 5 hRows.z_admissible (by omega)
  have zB6bound := backCarry_bounded Z (K + 1) 6 hRows.z_admissible.2.2.1
  have hZ5lower : 9 ≤ Z 5 := by omega
  have zL6eq : carry Z 6 = (Z 5 + carry Z 5) / 10 := by rfl
  have zy5 := entry_ng_balance Z Y (K + 1) 5 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy5
  have hYCases : Y 5 = 9 ∨ Y 5 ≤ 3 := by
    by_cases hn : Z 5 = 9
    · have zl : carry Z 6 = 0 := by omega
      have zb : backCarry Z (K + 1) 6 = 1 := by omega
      exact Or.inl (by omega)
    · have zl : carry Z 6 = 1 := by omega
      exact Or.inr (by omega)
  have y4 := boundary_large_ports Y (K + 1) 4 hRows.y_admissible
    (by omega) (by omega)
  have yL5 : carry Y 5 = 1 := y4.1
  have yb5 := entry_backward Y (K + 1) 5 hRows.y_admissible (by omega)
  have yB6bound := backCarry_bounded Y (K + 1) 6 hRows.y_admissible.2.2.1
  have yL6eq : carry Y 6 = (Y 5 + carry Y 5) / 10 := by rfl
  have ya5 := entry_ng_balance Y A (K + 1) 5 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya5
  have hA5small : A 5 ≤ 9 := by
    rcases hYCases with hNine | hSmall
    · have yl : carry Y 6 = 1 := by omega
      have yb : backCarry Y (K + 1) 6 = 0 := by omega
      omega
    · have yl : carry Y 6 = 0 := by omega
      omega
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have hABMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have aL6bound := carry_bounded A V hC.incoming_admissible.2.2.1 6 (by omega)
  have aB5bound := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aL6eq : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
  have aL6 : carry A 6 = 0 := by
    rcases hBCases with hFour | hNine <;> omega
  have hA5eight : A 5 ≤ 8 := by omega
  have a5 := boundary_small_ports A V 5 hC.incoming_admissible hRoom hA5eight
  have aB5 : backCarry A V 5 = 0 := a5.2
  have hACases : (B 5 = 4 ∧ A 5 = 2) ∨ (B 5 = 9 ∧ A 5 = 7) := by
    rcases hBCases with hFour | hNine
    · exact Or.inl ⟨hFour, by omega⟩
    · exact Or.inr ⟨hNine, by omega⟩
  have hY5small : Y 5 ≤ 3 := by
    rcases hYCases with hNine | hSmall
    · have yl : carry Y 6 = 1 := by omega
      have yb : backCarry Y (K + 1) 6 = 0 := by omega
      omega
    · exact hSmall
  have yL6 : carry Y 6 = 0 := by omega
  have hZ5large : 10 ≤ Z 5 := by
    by_contra hn
    have hz : Z 5 = 9 := by omega
    have zl : carry Z 6 = 0 := by omega
    have zb : backCarry Z (K + 1) 6 = 1 := by omega
    omega
  have zL6 : carry Z 6 = 1 := by omega
  have hB5four : B 5 = 4 := by
    rcases hACases with hFour | hNine
    · exact hFour.1
    · have hA5seven : A 5 = 7 := hNine.2
      have hY5three : Y 5 = 3 := by omega
      have hZ5eleven : Z 5 = 11 := by omega
      have zB6 : backCarry Z (K + 1) 6 = 1 := by omega
      have hQEleven := hQBound.2.1 hZ5eleven
      have hBad :
          Direct196Nongrowth.KFourGrowingNineHighObstruction.GrowingNineHighCut Q Z K 6 := {
        previous := by simpa only [Nat.reduceSub] using hQEleven.1
        q_low := hQEleven.2.1
        q_back := hQEleven.2.2
        z_low := zL6
        z_back := zB6
      }
      exact False.elim
        (Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
          Q Z K 6 hRows.w_admissible hRows.z_admissible
          hRows.w_growth hRows.wz_columns (by decide) (by omega) hBad)
  have hA5two : A 5 = 2 := by omega
  have hY5zero : Y 5 = 0 := by omega
  have yB6 : backCarry Y (K + 1) 6 = 1 := by omega
  have hZ5ten : Z 5 = 10 := by omega
  have zB6 : backCarry Z (K + 1) 6 = 0 := by omega
  have bL6 : carry B 6 = 0 := by omega
  exact ⟨hA5two, hB5four, hG5, hY5zero, hZ5ten,
    aL6, aB5, bL6, bB6, gL6, gB6, yL6, yB6, zL6, zB6,
    hQBound.2.2 hZ5ten⟩

theorem same_supplied_zero_third_eleven_nine_ancestry
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1))) := by
  have hOld := same_supplied_zero_third_eleven_four_restriction
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4 hE5
  have hBoundary := hOld.1.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hOld.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hArm :
      columnSum y M 4 = 15 ∧ columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      backCarry (columnSum z R) (K + 1) 5 = 1 ∧
      backCarry (columnSum y M) (K + 1) 5 = 0 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2.1,
        hEleven.2.2.2.2.2.1, hEleven.2.2.2.2.2.2⟩
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, _hBalance, _hEmission, _hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  exact zero_third_eleven_nine_ancestry
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U hRows hFirst4 hC hVK hIncoming hNine hA7 hBBack
    hProfile.1 hProfile.2.1 hArm.2.2.2.1 hArm.1 hArm.2.2.2.2
    hA11 hArm.2.1 hArm.2.2.1 hE4 hE5

#print axioms zero_third_eleven_nine_ancestry
#print axioms same_supplied_zero_third_eleven_nine_ancestry
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
#print axioms Direct196Nongrowth.KFourGrowingNineHighObstruction.GrowingNineHighCut

#print axioms zero_third_eleven_four_restriction
#print axioms same_supplied_zero_third_eleven_four_restriction

#print axioms zero_third_eight_next_nine
#print axioms same_supplied_zero_third_eight_next_nine

#print axioms zero_third_upper_boundary_next_terminal
#print axioms zero_third_upper_boundary_final_low
#print axioms same_supplied_zero_third_final_low_boundary
#print axioms zero_third_boundary_fourteen_impossible
#print axioms terminal_five_fourteen_next_gt_ten
#print axioms terminal_five_thirteen_reflected_zero

#print axioms first_high_at_four_previous_odd
#print axioms same_supplied_zero_third_boundary_split

#print axioms zero_third_upper_nine_impossible
#print axioms same_supplied_zero_third_upper_nine

#print axioms zero_third_entry_ne_six
#print axioms same_supplied_zero_third_initial_six

#print axioms actual_final_low_context
#print axioms odd_zero_ports_force_eighteen_band
#print axioms odd_zero_ports_terminal_gap
#print axioms same_supplied_zero_third_final_low
#print axioms OriginalZeroThirdFinalLow
#print axioms Direct196Nongrowth.KFourUnitFourMiddleTerminalCore.nongrowing_eighteen_band
#print axioms Direct196Nongrowth.KFourUnitFourMiddleTerminalCore.no_long_eighteen_band
#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix
#print axioms Direct196Nongrowth.KFourUnitFourEarlierHighActual.same_supplied_earlier_high

/-- The next complete ancestor/forward column excludes the second arm's
E4=4,E5=9 continuation. Room follows from the SAME minimum at4. -/
theorem zero_third_eleven_four_not_nine
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) : E 5 ≠ 9 := by
  intro hE5
  have hState := zero_third_eleven_nine_ancestry
    P Q Z Y A B G E K V U hRows hFirst hC hVK hIncoming hNine
    hA7 hBBack hQ4 hZ7 hZBack hY15 hYBack hA11 hB9 hG9 hE4 hE5
  obtain ⟨hA5, _hB5, _hG5, _hY5, _hZ5,
    aL6, aB5, bL6, bB6, _gL6, gB6, yL6, yB6, zL6, zB6, hQCases⟩ := hState
  have hHalf := hFirst.half
  have hK : 9 ≤ K := by omega
  have hUV := hC.width
  have hQRoom : 6 < K := by omega
  have hZRoom : 6 < K + 1 := by omega
  have hARoom : 6 < V := by omega
  have hBRoom : 6 < U := by omega
  have qz6 := entry_growing_balance Q Z K 6 hRows.w_admissible
    (by decide) hQRoom hRows.w_growth hRows.wz_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at qz6
  have q6bound := hRows.w_admissible.2.2.1 6 hQRoom
  have qL7eq : carry Q 7 = (Q 6 + carry Q 6) / 10 := by rfl
  have qb5 := entry_backward Q K 5 hRows.w_admissible (by omega)
  have qb6 := entry_backward Q K 6 hRows.w_admissible hQRoom
  have hZLower : 8 ≤ Z 6 := by
    rcases hQCases with hNine | hEighteen
    · have hQ5 := hNine.2.1
      have qL6 := hNine.2.2.1
      have qB6 := hNine.2.2.2
      have qB5 : backCarry Q K 5 = 0 := by omega
      have hQ6small : Q 6 ≤ 9 := by omega
      have qL7 : carry Q 7 = 0 := by omega
      omega
    · have hQ5 := hEighteen.1
      have qL6 := hEighteen.2
      have hp := boundary_large_ports Q K 5 hRows.w_admissible
        (by omega) (by omega)
      have qB5 : backCarry Q K 5 = 1 := hp.2
      by_cases hs : Q 6 ≤ 8
      · have qL7 : carry Q 7 = 0 := by omega
        omega
      · have qL7 : carry Q 7 = 1 := by omega
        omega
  have zb6 := entry_backward Z (K + 1) 6 hRows.z_admissible hZRoom
  have hZUpper : Z 6 ≤ 9 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    hZRoom hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have yb6 := entry_backward Y (K + 1) 6 hRows.y_admissible hZRoom
  have yB7bound := backCarry_bounded Y (K + 1) 7 hRows.y_admissible.2.2.1
  have yL7eq : carry Y 7 = (Y 6 + carry Y 6) / 10 := by rfl
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    hZRoom hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have bb6 := entry_backward B U 6 hC.outgoing.source_admissible hBRoom
  have hB6small : B 6 ≤ 9 := by omega
  have bL7eq : carry B 7 = (B 6 + carry B 6) / 10 := by rfl
  have bL7 : carry B 7 = 0 := by omega
  have bg6 := entry_ng_balance B G U 6 hC.outgoing.source_admissible
    hBRoom hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg6
  have gb6 := entry_backward G U 6 hC.outgoing.middle_admissible hBRoom
  have hG6small : G 6 ≤ 9 := by omega
  have hB6four : B 6 ≤ 4 := by omega
  have hABMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab6 := entry_growing_balance A B V 6 hC.incoming_admissible
    (by decide) hARoom hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab6
  have aL7eq : carry A 7 = (A 6 + carry A 6) / 10 := by rfl
  have hZCases : Z 6 = 8 ∨ Z 6 = 9 := by omega
  rcases hZCases with hEight | hNine
  · have zL7 : carry Z 7 = 0 := by omega
    have hYLarge : 17 ≤ Y 6 := by omega
    have yp := boundary_large_ports Y (K + 1) 6 hRows.y_admissible
      hZRoom (by omega)
    have yL7 : carry Y 7 = 1 := yp.1
    have hALarge : 14 ≤ A 6 := by omega
    have ap := boundary_large_ports A V 6 hC.incoming_admissible
      hARoom (by omega)
    have aL7 : carry A 7 = 1 := ap.1
    have aB6 : backCarry A V 6 = 1 := ap.2
    omega
  · have zB7 : backCarry Z (K + 1) 7 = 0 := by omega
    have zL7 : carry Z 7 = 1 := by omega
    have hYNine : Y 6 = 9 := by omega
    have yB7 : backCarry Y (K + 1) 7 = 1 := by omega
    have yL7 : carry Y 7 = 0 := by omega
    have hANine : A 6 = 9 := by omega
    have aL7 : carry A 7 = 0 := by omega
    omega

theorem same_supplied_zero_third_eleven_four_not_nine
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18)) := by
  have hOld := same_supplied_zero_third_eleven_nine_ancestry
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4
  have hBoundary := hOld.1.1.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hOld.1.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hArm :
      columnSum y M 4 = 15 ∧ columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      backCarry (columnSum z R) (K + 1) 5 = 1 ∧
      backCarry (columnSum y M) (K + 1) 5 = 0 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2.1,
        hEleven.2.2.2.2.2.1, hEleven.2.2.2.2.2.2⟩
  have hNext := (hOld.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15).2 hA11
  have hAllowed := (hNext.2.1 hE4).2
  have hPriorExcluded := hOld.1.2 w K v J hKeep hRows hZero
    m hFirst 3 k hTail rfl hA7 hQ15 hA11 hE4
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, _hBalance, _hEmission, _hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hNoNine := zero_third_eleven_four_not_nine
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U hRows hFirst4 hC hVK hIncoming hNine hA7 hBBack
    hProfile.1 hProfile.2.1 hArm.2.2.2.1 hArm.1 hArm.2.2.2.2
    hA11 hArm.2.1 hArm.2.2.1 hE4
  refine ⟨hNoNine, ?_⟩
  rcases hAllowed with hNine | hRange
  · exact False.elim (hNoNine hNine)
  · have hLower := hRange.1
    have hUpper := hRange.2
    have hNotThirteen := hPriorExcluded.1
    have hNotSixteen := hPriorExcluded.2
    omega

#print axioms zero_third_eleven_four_not_nine
#print axioms same_supplied_zero_third_eleven_four_not_nine

private theorem retained_q_fifth_next_lower
    (Q Z : Nat → Nat) (K : Nat)
    (hQ : Admissible K Q) (hGrow : carry Q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns Q K i = Z i)
    (hRoom : 6 < K)
    (hCases : (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1)) : 8 ≤ Z 6 := by
  have hEq := entry_growing_balance Q Z K 6 hQ
    (by decide) hRoom hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at hEq
  have hBound := hQ.2.2.1 6 hRoom
  have hLow : carry Q 7 = (Q 6 + carry Q 6) / 10 := by rfl
  have hb5 := entry_backward Q K 5 hQ (by omega)
  have hb6 := entry_backward Q K 6 hQ hRoom
  rcases hCases with hNine | hEighteen
  · have hQ5 := hNine.1
    have qL6 := hNine.2.1
    have qB6 := hNine.2.2
    have qB5 : backCarry Q K 5 = 0 := by omega
    have hSmall : Q 6 ≤ 9 := by omega
    have qL7 : carry Q 7 = 0 := by omega
    omega
  · have hQ5 := hEighteen.1
    have qL6 := hEighteen.2
    have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
    have qB5 : backCarry Q K 5 = 1 := hp.2
    by_cases hs : Q 6 ≤ 8
    · have qL7 : carry Q 7 = 0 := by omega
      omega
    · have qL7 : carry Q 7 = 1 := by omega
      omega

/-- Complete final-low columns5 and6 retain the free F/H orientation,
but force the small successor of the5,4,18 prefix to be9. -/
private theorem terminal_five_four_eighteen_small_next
    (E : Nat → Nat) (L : Nat)
    (hLow : LowWordContext E L) (hRoom : 6 < L)
    (hTriple : TripleLowCut E L 3)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4) (hE5 : E 5 = 18)
    (hE6 : E 6 = 8 ∨ E 6 = 9) :
    E 6 = 9 ∧ backCarry E L 6 = 0 ∧ backCarry E L 7 = 0 ∧
      carry E 7 = 1 ∧ row1 E L 6 = 9 ∧
      row2 E L 6 + 9 * backCarry (row1 E L) L 6 = 9 := by
  have haF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have eL3 : carry E 3 = 0 := hTriple.1
  have ep3 := boundary_small_ports E L 3 hLow.admissible (by omega) (by omega)
  have eL4 : carry E 4 = 0 := ep3.1
  have eB3 : backCarry E L 3 = 0 := ep3.2
  have ep4 := boundary_small_ports E L 4 hLow.admissible (by omega) (by omega)
  have eL5 : carry E 5 = 0 := ep4.1
  have eB4 : backCarry E L 4 = 0 := ep4.2
  have ep5 := boundary_large_ports E L 5 hLow.admissible (by omega) (by omega)
  have eL6 : carry E 6 = 1 := ep5.1
  have eB5 : backCarry E L 5 = 1 := ep5.2
  have ef3 := entry_ng_balance E (row1 E L) L 3 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef4 := entry_ng_balance E (row1 E L) L 4 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef5 := entry_ng_balance E (row1 E L) L 5 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef3 ef4 ef5
  have hF3 : row1 E L 3 = 10 := by omega
  have hF4 : row1 E L 4 = 9 := by omega
  have hF5 : row1 E L 5 = 16 + backCarry E L 6 := by omega
  have fp3 := boundary_large_ports (row1 E L) L 3 haF (by omega) (by omega)
  have fL4 : carry (row1 E L) 4 = 1 := fp3.1
  have fL5 : carry (row1 E L) 5 = 1 := by
    have h : carry (row1 E L) 5 =
        (row1 E L 4 + carry (row1 E L) 4) / 10 := by rfl
    omega
  have fp5 := boundary_large_ports (row1 E L) L 5 haF (by omega) (by omega)
  have fL6 : carry (row1 E L) 6 = 1 := fp5.1
  have fB5 : backCarry (row1 E L) L 5 = 1 := fp5.2
  have fb4 := entry_backward (row1 E L) L 4 haF (by omega)
  have fB4 : backCarry (row1 E L) L 4 = 1 := by omega
  have fh4 := entry_ng_balance (row1 E L) (row2 E L) L 4 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh5 := entry_ng_balance (row1 E L) (row2 E L) L 5 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh4 fh5
  have hH4 : row2 E L 4 = 0 := by omega
  have hp4 := boundary_small_ports (row2 E L) L 4 haH (by omega) (by omega)
  have hL5 : carry (row2 E L) 5 = 0 := hp4.1
  have hH5 : row2 E L 5 =
      13 + 2 * backCarry E L 6 + backCarry (row1 E L) L 6 := by omega
  have hp5 := boundary_large_ports (row2 E L) L 5 haH (by omega) (by omega)
  have hL6 : carry (row2 E L) 6 = 1 := hp5.1
  have hB5 : backCarry (row2 E L) L 5 = 1 := hp5.2
  have hd5 := entry_ng_balance (row2 E L) (row3 E L) L 5 haH
    (by omega) hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at hd5
  have hD5 := hLow.whole_low 5 (by omega)
  have eB6 : backCarry E L 6 = 0 := by omega
  have ef6 := entry_ng_balance E (row1 E L) L 6 hLow.admissible
    hRoom hLow.source_nongrowing (by intro i _hi; rfl)
  have fh6 := entry_ng_balance (row1 E L) (row2 E L) L 6 haF
    hRoom hLow.first_nongrowing (by intro i _hi; rfl)
  have hd6 := entry_ng_balance (row2 E L) (row3 E L) L 6 haH
    hRoom hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef6 fh6 hd6
  have eL7eq : carry E 7 = (E 6 + carry E 6) / 10 := by rfl
  have hD6 := hLow.whole_low 6 hRoom
  have hENine : E 6 = 9 := by
    rcases hE6 with hEight | hNine
    · have eL7 : carry E 7 = 0 := by omega
      have hF6large : 17 ≤ row1 E L 6 := by omega
      have fp6 := boundary_large_ports (row1 E L) L 6 haF hRoom (by omega)
      have fL7 : carry (row1 E L) 7 = 1 := fp6.1
      have fB6 : backCarry (row1 E L) L 6 = 1 := fp6.2
      have hH6large : 15 ≤ row2 E L 6 := by omega
      have hp6 := boundary_large_ports (row2 E L) L 6 haH hRoom (by omega)
      have hL7 : carry (row2 E L) 7 = 1 := hp6.1
      have hB6 : backCarry (row2 E L) L 6 = 1 := hp6.2
      omega
    · exact hNine
  have eb6 := entry_backward E L 6 hLow.admissible hRoom
  have eB7 : backCarry E L 7 = 0 := by omega
  have eL7 : carry E 7 = 1 := by omega
  have hF6 : row1 E L 6 = 9 := by omega
  have fL7 : carry (row1 E L) 7 = 1 := by
    have h : carry (row1 E L) 7 =
        (row1 E L 6 + carry (row1 E L) 6) / 10 := by rfl
    omega
  have fb6 := entry_backward (row1 E L) L 6 haF hRoom
  have fB7bound := backCarry_bounded (row1 E L) L 7 haF.2.2.1
  have hFBack : backCarry (row1 E L) L 6 =
      backCarry (row1 E L) L 7 := by omega
  exact ⟨hENine, eB6, eB7, eL7, hF6, by omega⟩

/-- The remaining large second-arm emission must be18. Its next
complete ancestor/terminal column is correlated, with the F/H bit free. -/
theorem zero_third_eleven_large_next
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hTriple : TripleLowCut E (U + 1) 3)
    (hE3 : E 3 = 5) (hLarge : 17 ≤ E 5) :
    E 5 = 18 ∧ A 5 = 1 ∧ B 5 = 3 ∧ G 5 = 8 ∧ Y 5 = 0 ∧ Z 5 = 10 ∧
      carry A 6 = 0 ∧ backCarry A V 5 = 0 ∧
      carry B 6 = 0 ∧ backCarry B U 6 = 1 ∧
      carry G 6 = 0 ∧ backCarry G U 6 = 0 ∧
      carry Y 6 = 0 ∧ backCarry Y (K + 1) 6 = 0 ∧
      carry Z 6 = 1 ∧ backCarry Z (K + 1) 6 = 0 ∧
      Z 6 = 9 ∧ Y 6 = 9 ∧ A 6 = 18 ∧ B 6 = 10 ∧ G 6 = 1 ∧ E 6 = 9 ∧
      backCarry B U 7 = 1 ∧ backCarry E (U + 1) 6 = 0 ∧
      backCarry E (U + 1) 7 = 0 ∧ carry E 7 = 1 ∧
      row1 E (U + 1) 6 = 9 ∧
      row2 E (U + 1) 6 + 9 * backCarry (row1 E (U + 1)) (U + 1) 6 = 9 ∧
      ((Q 4 = 1 ∧ Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
       (Q 5 = 18 ∧ carry Q 6 = 1)) := by
  have hHalf := hFirst.half
  have hK : 9 ≤ K := by omega
  have hUV := hC.width
  have hRoom : 5 < V := by omega
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC hRoom hIncoming hNine hA7 hBBack
  have bL4 : carry B 4 = 1 := hPorts.2.1
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  have bL5 : carry B 5 = 1 := by
    have h : carry B 5 = (B 4 + carry B 4) / 10 := by rfl
    omega
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  have bB5bound := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have bB5 : backCarry B U 5 = 0 := by omega
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have gB4 : backCarry G U 4 = 0 := by omega
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  have gB5bound := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB5 : backCarry G U 5 = 0 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have hG5small : G 5 ≤ 9 := by omega
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hG5eight : G 5 ≤ 8 := by
    by_contra hn
    have hNine : G 5 = 9 := by omega
    have gl : carry G 6 = 1 := by omega
    omega
  have gL6 : carry G 6 = 0 := by omega
  have hG5large : 7 ≤ G 5 := by omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have hB5small : B 5 ≤ 9 := by omega
  have bB6bound := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have bL6eq : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hB5eight : B 5 ≤ 8 := by
    by_contra hn
    have hNine : B 5 = 9 := by omega
    have bl : carry B 6 = 1 := by omega
    omega
  have bL6 : carry B 6 = 0 := by omega
  have hB5 : B 5 = 3 := by omega
  have hQBound := retained_q_four_next_bound Q Z K hRows.w_admissible
    hRows.w_growth hRows.wz_columns (by omega) hQ4
  have hZ5upper : Z 5 ≤ 11 := hQBound.1
  have z4 := boundary_small_ports Z (K + 1) 4 hRows.z_admissible
    (by omega) (by omega)
  have zL5 : carry Z 5 = 0 := z4.1
  have zb5 := entry_backward Z (K + 1) 5 hRows.z_admissible (by omega)
  have zB6bound := backCarry_bounded Z (K + 1) 6 hRows.z_admissible.2.2.1
  have hZ5lower : 9 ≤ Z 5 := by omega
  have zL6eq : carry Z 6 = (Z 5 + carry Z 5) / 10 := by rfl
  have zy5 := entry_ng_balance Z Y (K + 1) 5 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy5
  have hYCases : Y 5 = 9 ∨ Y 5 ≤ 3 := by
    by_cases hn : Z 5 = 9
    · have zl : carry Z 6 = 0 := by omega
      have zb : backCarry Z (K + 1) 6 = 1 := by omega
      exact Or.inl (by omega)
    · have zl : carry Z 6 = 1 := by omega
      exact Or.inr (by omega)
  have y4 := boundary_large_ports Y (K + 1) 4 hRows.y_admissible
    (by omega) (by omega)
  have yL5 : carry Y 5 = 1 := y4.1
  have yb5 := entry_backward Y (K + 1) 5 hRows.y_admissible (by omega)
  have yB6bound := backCarry_bounded Y (K + 1) 6 hRows.y_admissible.2.2.1
  have yL6eq : carry Y 6 = (Y 5 + carry Y 5) / 10 := by rfl
  have ya5 := entry_ng_balance Y A (K + 1) 5 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya5
  have hA5small : A 5 ≤ 9 := by
    rcases hYCases with hNine | hSmall
    · have yl : carry Y 6 = 1 := by omega
      have yb : backCarry Y (K + 1) 6 = 0 := by omega
      omega
    · have yl : carry Y 6 = 0 := by omega
      omega
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have hABMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have aB5bound := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aL6eq : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
  have hA5eight : A 5 ≤ 8 := by
    by_contra hn
    have hNine : A 5 = 9 := by omega
    have al : carry A 6 = 1 := by omega
    omega
  have a5 := boundary_small_ports A V 5 hC.incoming_admissible hRoom hA5eight
  have aL6 : carry A 6 = 0 := a5.1
  have aB5 : backCarry A V 5 = 0 := a5.2
  have hA5 : A 5 = 1 := by omega
  have hY5small : Y 5 ≤ 3 := by
    rcases hYCases with hNine | hSmall
    · have yl : carry Y 6 = 1 := by omega
      have yb : backCarry Y (K + 1) 6 = 0 := by omega
      omega
    · exact hSmall
  have yL6 : carry Y 6 = 0 := by omega
  have hY5 : Y 5 = 0 := by omega
  have yB6 : backCarry Y (K + 1) 6 = 0 := by omega
  have hZ5large : 10 ≤ Z 5 := by
    by_contra hn
    have hnine : Z 5 = 9 := by omega
    have zl : carry Z 6 = 0 := by omega
    have zb : backCarry Z (K + 1) 6 = 1 := by omega
    omega
  have zL6 : carry Z 6 = 1 := by omega
  have hZ5 : Z 5 = 10 := by omega
  have zB6 : backCarry Z (K + 1) 6 = 0 := by omega
  have hQCases := hQBound.2.2 hZ5
  have hQShort : (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1) := by
    rcases hQCases with hNine | hEighteen
    · exact Or.inl hNine.2
    · exact Or.inr hEighteen
  have hZ6lower := retained_q_fifth_next_lower Q Z K hRows.w_admissible
    hRows.w_growth hRows.wz_columns (by omega) hQShort
  have zb6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  have hZ6upper : Z 6 ≤ 9 := by omega
  have yb6 := entry_backward Y (K + 1) 6 hRows.y_admissible (by omega)
  have hY6small : Y 6 ≤ 9 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have hZ6 : Z 6 = 9 := by
    by_contra hn
    have hEight : Z 6 = 8 := by omega
    have zl : carry Z 7 = 0 := by omega
    omega
  have zB7 : backCarry Z (K + 1) 7 = 0 := by omega
  have zL7 : carry Z 7 = 1 := by omega
  have hY6 : Y 6 = 9 := by omega
  have yB7 : backCarry Y (K + 1) 7 = 0 := by omega
  have yL7 : carry Y 7 = 0 := by
    have h : carry Y 7 = (Y 6 + carry Y 6) / 10 := by rfl
    omega
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have hA6 : A 6 = 18 := by omega
  have a6 := boundary_large_ports A V 6 hC.incoming_admissible (by omega) (by omega)
  have aL7 : carry A 7 = 1 := a6.1
  have aB6 : backCarry A V 6 = 1 := a6.2
  have ab6 := entry_growing_balance A B V 6 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab6
  have hB6 : B 6 = 10 := by omega
  have b6 := boundary_large_ports B U 6 hC.outgoing.source_admissible
    (by omega) (by omega)
  have bL7 : carry B 7 = 1 := b6.1
  have bB6 : backCarry B U 6 = 1 := b6.2
  have hG5 : G 5 = 8 := by omega
  have hE5 : E 5 = 18 := by omega
  have bg6 := entry_ng_balance B G U 6 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg6
  have bB7bound := backCarry_bounded B U 7 hC.outgoing.source_admissible.2.2.1
  have hG6small : G 6 ≤ 1 := by omega
  have g6 := boundary_small_ports G U 6 hC.outgoing.middle_admissible
    (by omega) (by omega)
  have gL7 : carry G 7 = 0 := g6.1
  have gB6 : backCarry G U 6 = 0 := g6.2
  have ge6 := entry_growing_balance G E U 6 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge6
  have hE6cases : E 6 = 8 ∨ E 6 = 9 := by omega
  have hTerminal := terminal_five_four_eighteen_small_next E (U + 1)
    hC.final_low (by omega) hTriple hE3 hE4 hE5 hE6cases
  have hE6 : E 6 = 9 := hTerminal.1
  have hG6 : G 6 = 1 := by omega
  have bB7 : backCarry B U 7 = 1 := by omega
  exact ⟨hE5, hA5, hB5, hG5, hY5, hZ5, aL6, aB5, bL6, bB6,
    gL6, gB6, yL6, yB6, zL6, zB6, hZ6, hY6, hA6, hB6, hG6, hE6,
    bB7, hTerminal.2.1, hTerminal.2.2.1, hTerminal.2.2.2.1,
    hTerminal.2.2.2.2.1, hTerminal.2.2.2.2.2, hQCases⟩

theorem same_supplied_zero_third_eleven_large_next
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1)))) := by
  have hOld := same_supplied_zero_third_eleven_four_not_nine
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4
  have hBoundary := hOld.1.1.1.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hOld.1.1.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hArm :
      columnSum y M 4 = 15 ∧ columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      backCarry (columnSum z R) (K + 1) 5 = 1 ∧
      backCarry (columnSum y M) (K + 1) 5 = 0 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2.1,
        hEleven.2.2.2.2.2.1, hEleven.2.2.2.2.2.2⟩
  have hOldCases := (hOld.2 w K v J hKeep hRows hZero
    m hFirst 3 k hTail rfl hA7 hQ15 hA11 hE4).2
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, hBalance, _hEmission, hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hE3 : columnSum e L 3 = 5 := by
    rw [hA7, hBBack] at hBalance
    omega
  have hLargeResult : 17 ≤ columnSum e L 5 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1)) := by
    intro hLarge
    exact zero_third_eleven_large_next
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      K V U hRows hFirst4 hC hVK hIncoming hNine hA7 hBBack
      hProfile.1 hProfile.2.1 hArm.2.2.2.1 hArm.1 hArm.2.2.2.2
      hA11 hArm.2.1 hArm.2.2.1 hE4 hTriple hE3 hLarge
  constructor
  · rcases hOldCases with hFourteen | hFifteen | hSeventeen | hEighteen
    · exact Or.inl hFourteen
    · exact Or.inr (Or.inl hFifteen)
    · have hEighteen := (hLargeResult (by omega)).1
      omega
    · exact Or.inr (Or.inr hEighteen)
  · intro hEighteen
    exact hLargeResult (by omega)

#print axioms zero_third_eleven_large_next
#print axioms same_supplied_zero_third_eleven_large_next

private theorem terminal_five_four_fourteen_back
    (E : Nat → Nat) (L : Nat)
    (hLow : LowWordContext E L) (hRoom : 5 < L)
    (hTriple : TripleLowCut E L 3)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    backCarry E L 6 = 1 := by
  have haF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have eL3 : carry E 3 = 0 := hTriple.1
  have fL3 : carry (row1 E L) 3 = 0 := hTriple.2.1
  have ep3 := boundary_small_ports E L 3 hLow.admissible (by omega) (by omega)
  have eL4 : carry E 4 = 0 := ep3.1
  have eB3 : backCarry E L 3 = 0 := ep3.2
  have ep4 := boundary_small_ports E L 4 hLow.admissible (by omega) (by omega)
  have eL5 : carry E 5 = 0 := ep4.1
  have eB4 : backCarry E L 4 = 0 := ep4.2
  have ep5 := boundary_large_ports E L 5 hLow.admissible hRoom (by omega)
  have eL6 : carry E 6 = 1 := ep5.1
  have eB5 : backCarry E L 5 = 1 := ep5.2
  have eB6bound := backCarry_bounded E L 6 hLow.admissible.2.2.1
  by_contra hn
  have eB6 : backCarry E L 6 = 0 := by omega
  have ef3 := entry_ng_balance E (row1 E L) L 3 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef4 := entry_ng_balance E (row1 E L) L 4 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef5 := entry_ng_balance E (row1 E L) L 5 hLow.admissible
    hRoom hLow.source_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef3 ef4 ef5
  have hF3 : row1 E L 3 = 10 := by omega
  have hF4 : row1 E L 4 = 9 := by omega
  have hF5 : row1 E L 5 = 8 := by omega
  have fp3 := boundary_large_ports (row1 E L) L 3 haF (by omega) (by omega)
  have fL4 : carry (row1 E L) 4 = 1 := fp3.1
  have fB3 : backCarry (row1 E L) L 3 = 1 := fp3.2
  have fL5 : carry (row1 E L) 5 = 1 := by
    have he : carry (row1 E L) 5 =
        (row1 E L 4 + carry (row1 E L) 4) / 10 := by rfl
    omega
  have fp5 := boundary_small_ports (row1 E L) L 5 haF hRoom (by omega)
  have fL6 : carry (row1 E L) 6 = 0 := fp5.1
  have fB5 : backCarry (row1 E L) L 5 = 0 := fp5.2
  have fb4 := entry_backward (row1 E L) L 4 haF (by omega)
  have fB4 : backCarry (row1 E L) L 4 = 0 := by omega
  have fh3 := entry_ng_balance (row1 E L) (row2 E L) L 3 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh4 := entry_ng_balance (row1 E L) (row2 E L) L 4 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh5 := entry_ng_balance (row1 E L) (row2 E L) L 5 haF
    hRoom hLow.first_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh3 fh4 fh5
  have hH3 : row2 E L 3 = 0 := by omega
  have hH4 : row2 E L 4 = 9 := by omega
  have hp3 := boundary_small_ports (row2 E L) L 3 haH (by omega) (by omega)
  have hL4 : carry (row2 E L) 4 = 0 := hp3.1
  have hL5 : carry (row2 E L) 5 = 0 := by
    have he : carry (row2 E L) 5 =
        (row2 E L 4 + carry (row2 E L) 4) / 10 := by rfl
    omega
  have hH5 : 17 ≤ row2 E L 5 := by omega
  have hp5 := boundary_large_ports (row2 E L) L 5 haH hRoom (by omega)
  have hL6 : carry (row2 E L) 6 = 1 := hp5.1
  have hB5 : backCarry (row2 E L) L 5 = 1 := hp5.2
  have hd5 := entry_ng_balance (row2 E L) (row3 E L) L 5 haH
    hRoom hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at hd5
  have hD5 := hLow.whole_low 5 hRoom
  omega

private theorem terminal_five_four_fourteen_next
    (E : Nat → Nat) (L : Nat)
    (hLow : LowWordContext E L) (hRoom : 6 < L)
    (hTriple : TripleLowCut E L 3)
    (hE3 : E 3 = 5) (hE4 : E 4 = 4) (hE5 : E 5 = 14)
    (hUpper : E 6 ≤ 14) :
    backCarry E L 6 = 1 ∧ (E 6 = 11 ∨ E 6 = 12 ∨ E 6 = 14) := by
  have eB6 := terminal_five_four_fourteen_back E L hLow (by omega)
    hTriple hE3 hE4 hE5
  have haF : Admissible L (row1 E L) := by
    simpa only [row1, nextWidth, hLow.source_nongrowing, if_true] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [row2, nextWidth, hLow.first_nongrowing, if_true] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have eL3 : carry E 3 = 0 := hTriple.1
  have fL3 : carry (row1 E L) 3 = 0 := hTriple.2.1
  have ep3 := boundary_small_ports E L 3 hLow.admissible (by omega) (by omega)
  have eL4 : carry E 4 = 0 := ep3.1
  have eB3 : backCarry E L 3 = 0 := ep3.2
  have ep4 := boundary_small_ports E L 4 hLow.admissible (by omega) (by omega)
  have eL5 : carry E 5 = 0 := ep4.1
  have eB4 : backCarry E L 4 = 0 := ep4.2
  have ep5 := boundary_large_ports E L 5 hLow.admissible (by omega) (by omega)
  have eL6 : carry E 6 = 1 := ep5.1
  have eB5 : backCarry E L 5 = 1 := ep5.2
  have ef3 := entry_ng_balance E (row1 E L) L 3 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef4 := entry_ng_balance E (row1 E L) L 4 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  have ef5 := entry_ng_balance E (row1 E L) L 5 hLow.admissible
    (by omega) hLow.source_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef3 ef4 ef5
  have hF3 : row1 E L 3 = 10 := by omega
  have hF4 : row1 E L 4 = 9 := by omega
  have hF5 : row1 E L 5 = 9 := by omega
  have fp3 := boundary_large_ports (row1 E L) L 3 haF (by omega) (by omega)
  have fL4 : carry (row1 E L) 4 = 1 := fp3.1
  have fB3 : backCarry (row1 E L) L 3 = 1 := fp3.2
  have fL5 : carry (row1 E L) 5 = 1 := by
    have he : carry (row1 E L) 5 =
        (row1 E L 4 + carry (row1 E L) 4) / 10 := by rfl
    omega
  have fL6 : carry (row1 E L) 6 = 1 := by
    have he : carry (row1 E L) 6 =
        (row1 E L 5 + carry (row1 E L) 5) / 10 := by rfl
    omega
  have fB6bound := backCarry_bounded (row1 E L) L 6 haF.2.2.1
  have fb5 := entry_backward (row1 E L) L 5 haF (by omega)
  have fBack5 : backCarry (row1 E L) L 5 = backCarry (row1 E L) L 6 := by omega
  have fb4 := entry_backward (row1 E L) L 4 haF (by omega)
  have fBack4 : backCarry (row1 E L) L 4 = backCarry (row1 E L) L 5 := by omega
  have fh3 := entry_ng_balance (row1 E L) (row2 E L) L 3 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh4 := entry_ng_balance (row1 E L) (row2 E L) L 4 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  have fh5 := entry_ng_balance (row1 E L) (row2 E L) L 5 haF
    (by omega) hLow.first_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at fh3 fh4 fh5
  have hH3small : row2 E L 3 ≤ 1 := by omega
  have hp3 := boundary_small_ports (row2 E L) L 3 haH (by omega) (by omega)
  have hL4 : carry (row2 E L) 4 = 0 := hp3.1
  have hH4small : row2 E L 4 ≤ 9 := by omega
  have hL5 : carry (row2 E L) 5 = 0 := by
    have he : carry (row2 E L) 5 =
        (row2 E L 4 + carry (row2 E L) 4) / 10 := by rfl
    omega
  have hH5 : row2 E L 5 + 9 * backCarry (row1 E L) L 6 = 9 := by omega
  have hL6 : carry (row2 E L) 6 = 0 := by
    have he : carry (row2 E L) 6 =
        (row2 E L 5 + carry (row2 E L) 5) / 10 := by rfl
    omega
  have eB7bound := backCarry_bounded E L 7 hLow.admissible.2.2.1
  have eb6 := entry_backward E L 6 hLow.admissible hRoom
  have hLower : 9 ≤ E 6 := by omega
  have eL7 : carry E 7 = 1 := by
    have he : carry E 7 = (E 6 + carry E 6) / 10 := by rfl
    omega
  have ef6 := entry_ng_balance E (row1 E L) L 6 hLow.admissible
    hRoom hLow.source_nongrowing (by intro i _hi; rfl)
  have fh6 := entry_ng_balance (row1 E L) (row2 E L) L 6 haF
    hRoom hLow.first_nongrowing (by intro i _hi; rfl)
  have hd5 := entry_ng_balance (row2 E L) (row3 E L) L 5 haH
    (by omega) hLow.second_nongrowing (by intro i _hi; rfl)
  have hd6 := entry_ng_balance (row2 E L) (row3 E L) L 6 haH
    hRoom hLow.second_nongrowing (by intro i _hi; rfl)
  simp only [Nat.reduceAdd] at ef6 fh6 hd5 hd6
  have fB7bound := backCarry_bounded (row1 E L) L 7 haF.2.2.1
  have fb6 := entry_backward (row1 E L) L 6 haF hRoom
  have fL7eq : carry (row1 E L) 7 =
      (row1 E L 6 + carry (row1 E L) 6) / 10 := by rfl
  have hB6bound := backCarry_bounded (row2 E L) L 6 haH.2.2.1
  have hb5 := entry_backward (row2 E L) L 5 haH (by omega)
  have hb6 := entry_backward (row2 E L) L 6 haH hRoom
  have hB7bound := backCarry_bounded (row2 E L) L 7 haH.2.2.1
  have hD5 := hLow.whole_low 5 (by omega)
  have hD6 := hLow.whole_low 6 hRoom
  refine ⟨eB6, ?_⟩
  by_cases hf : backCarry (row1 E L) L 6 = 1
  · have hFLarge : 9 ≤ row1 E L 6 := by omega
    have hFourteen : E 6 = 14 := by omega
    exact Or.inr (Or.inr hFourteen)
  · have fB6 : backCarry (row1 E L) L 6 = 0 := by omega
    have hHNine : row2 E L 5 = 9 := by omega
    have hBack5 : backCarry (row2 E L) L 5 =
        backCarry (row2 E L) L 6 := by omega
    have hB6 : backCarry (row2 E L) L 6 = 1 := by omega
    have hHLarge : 9 ≤ row2 E L 6 := by omega
    have hEleven : 11 ≤ E 6 := by
      by_contra hn
      have hFSmall : row1 E L 6 ≤ 2 := by omega
      have fL7 : carry (row1 E L) 7 = 0 := by omega
      omega
    have hNotThirteen : E 6 ≠ 13 := by
      intro hThirteen
      have hFSmall : row1 E L 6 ≤ 8 := by omega
      have fL7 : carry (row1 E L) 7 = 0 := by omega
      have hHLarge : 15 ≤ row2 E L 6 := by omega
      have hp6 := boundary_large_ports (row2 E L) L 6 haH hRoom (by omega)
      have hL7 : carry (row2 E L) 7 = 1 := hp6.1
      omega
    omega

/-- The remaining fourteen emission has a genuine reflected incoming
carry at6 and only three next emissions under the complete final-low rows. -/
theorem zero_third_eleven_fourteen_next
    (P A B G E : Nat → Nat) (K V U : Nat)
    (hFirst : FirstHighCut P K 3 4) (hVK : V = K + 1)
    (hC : CoupledRows A B G E V U)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hTriple : TripleLowCut E (U + 1) 3) (hE3 : E 3 = 5)
    (hG9 : G 4 = 9) (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    backCarry E (U + 1) 6 = 1 ∧ (E 6 = 11 ∨ E 6 = 12 ∨ E 6 = 14) := by
  have hHalf := hFirst.half
  have hUV := hC.width
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC (by omega) hIncoming hNine hA7 hBBack
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have gB4 : backCarry G U 4 = 0 := by omega
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  have gB5bound := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB5 : backCarry G U 5 = 0 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have hG5small : G 5 ≤ 9 := by omega
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hG5eight : G 5 ≤ 8 := by
    by_contra hn
    have hNine : G 5 = 9 := by omega
    have gl : carry G 6 = 1 := by omega
    omega
  have gL6 : carry G 6 = 0 := by omega
  have hG5 : G 5 = 4 := by omega
  have hRoom : 6 < U := by omega
  have ge6 := entry_growing_balance G E U 6 hC.outgoing.middle_admissible
    (by decide) hRoom hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge6
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have hG6bound := hC.outgoing.middle_admissible.2.2.1 6 hRoom
  have gL7eq : carry G 7 = (G 6 + carry G 6) / 10 := by rfl
  have hUpper : E 6 ≤ 14 := by
    by_cases hs : G 6 ≤ 8
    · have hp := boundary_small_ports G U 6 hC.outgoing.middle_admissible hRoom hs
      have gl := hp.1
      have gb := hp.2
      omega
    · by_cases hn : G 6 = 9
      · have gl : carry G 7 = 0 := by omega
        omega
      · have hp := boundary_large_ports G U 6 hC.outgoing.middle_admissible
          hRoom (by omega)
        have gl := hp.1
        have gb := hp.2
        omega
  exact terminal_five_four_fourteen_next E (U + 1)
    hC.final_low (by omega) hTriple hE3 hE4 hE5 hUpper

theorem same_supplied_zero_third_eleven_fourteen_next
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1))))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 12 ∨ columnSum e L 6 = 14)) := by
  have hOld := same_supplied_zero_third_eleven_large_next
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4 hE5
  have hBoundary := hOld.1.1.1.1.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hOld.1.1.1.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hArm :
      columnSum y M 4 = 15 ∧ columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      backCarry (columnSum z R) (K + 1) 5 = 1 ∧
      backCarry (columnSum y M) (K + 1) 5 = 0 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2.1,
        hEleven.2.2.2.2.2.1, hEleven.2.2.2.2.2.2⟩
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, hBalance, _hEmission, hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hE3 : columnSum e L 3 = 5 := by
    rw [hA7, hBBack] at hBalance
    omega
  exact zero_third_eleven_fourteen_next
    (columnSum v J) (columnSum x V) (columnSum b U)
    (columnSum g W) (columnSum e L) K V U
    hFirst4 hVK hC hIncoming hNine hA7 hBBack hTriple hE3
    hArm.2.2.1 hE4 hE5

#print axioms zero_third_eleven_fourteen_next
#print axioms same_supplied_zero_third_eleven_fourteen_next


private theorem retained_q_four_nine_ten_eleven_bound
    (Q Z : Nat → Nat) (K : Nat)
    (hQ : Admissible K Q) (hGrow : carry Q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns Q K i = Z i)
    (hRoom : 7 < K) (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (hZ6 : Z 6 = 10 ∨ Z 6 = 11) :
    Z 7 ≤ 13 := by
  have hShift4 : Q 4 + carry Q 5 = 1 + 10 * backCarry Q K 4 := by
    rcases hQ4 with hOne | hTen
    · have hp := boundary_small_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz5 := entry_growing_balance Q Z K 5 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz5
  have qB5bound := backCarry_bounded Q K 5 hQ.2.2.1
  have qL5bound := carry_bounded Q K hQ.2.2.1 5 (by omega)
  have qL6eq : carry Q 6 = (Q 5 + carry Q 5) / 10 := by rfl
  have hQ5 : Q 5 = 8 ∨ Q 5 = 17 := by
    by_cases hs : Q 5 ≤ 8
    · have hp := boundary_small_ports Q K 5 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      exact Or.inl (by omega)
    · by_cases hn : Q 5 = 9
      · omega
      · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        exact Or.inr (by omega)
  have hShift5 : Q 5 + carry Q 6 = 8 + 10 * backCarry Q K 5 := by
    rcases hQ5 with hEight | hSeventeen
    · have hp := boundary_small_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz6 := entry_growing_balance Q Z K 6 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz6
  have qB6bound := backCarry_bounded Q K 6 hQ.2.2.1
  have qL6bound := carry_bounded Q K hQ.2.2.1 6 (by omega)
  have qL7eq : carry Q 7 = (Q 6 + carry Q 6) / 10 := by rfl
  have hShift6 : Q 6 + carry Q 7 ≤ 3 + 10 * backCarry Q K 6 := by
    by_cases hs : Q 6 ≤ 8
    · have hp := boundary_small_ports Q K 6 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      omega
    · by_cases hn : Q 6 = 9
      · omega
      · have hp := boundary_large_ports Q K 6 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        omega
  have wz7 := entry_growing_balance Q Z K 7 hQ
    (by decide) hRoom hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz7
  have qB7bound := backCarry_bounded Q K 7 hQ.2.2.1
  have hQ7bound := hQ.2.2.1 7 hRoom
  by_cases hs : Q 7 ≤ 8
  · have hp := boundary_small_ports Q K 7 hQ hRoom hs
    have hl := hp.1
    have hb := hp.2
    omega
  · by_cases hn : Q 7 = 9
    · omega
    · have hp := boundary_large_ports Q K 7 hQ hRoom (by omega)
      have hl := hp.1
      have hb := hp.2
      omega

private theorem fourteen_fifth_ancestry
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    Z 5 = 9 ∧ carry Z 6 = 0 ∧ backCarry Z (K + 1) 6 = 1 ∧
      Y 5 = 9 ∧ carry Y 6 = 1 ∧ backCarry Y (K + 1) 6 = 0 ∧
      A 5 = 9 ∧ carry A 6 = 1 ∧ backCarry A V 5 = 0 ∧
      backCarry A V 6 = 0 ∧ B 5 = 1 ∧ carry B 6 = 0 ∧
      backCarry B U 6 = 1 ∧ G 5 = 4 ∧ carry G 6 = 0 ∧
      backCarry G U 5 = 0 := by
  have hHalf := hFirst.half
  have hK : 9 ≤ K := by omega
  have hUV := hC.width
  have hRoom : 5 < V := by omega
  have hPorts := next_boundary_prefix_ports A B G E V U
    hC hRoom hIncoming hNine hA7 hBBack
  have bL4 : carry B 4 = 1 := hPorts.2.1
  have hG3 : G 3 = 14 := hPorts.2.2.1
  have gL4 : carry G 4 = 1 := hPorts.2.2.2.1
  have gB3 : backCarry G U 3 = 1 := hPorts.2.2.2.2
  have bL5 : carry B 5 = 1 := by
    have h : carry B 5 = (B 4 + carry B 4) / 10 := by rfl
    omega
  have bb4 := entry_backward B U 4 hC.outgoing.source_admissible (by omega)
  have bB5bound := backCarry_bounded B U 5 hC.outgoing.source_admissible.2.2.1
  have bB5 : backCarry B U 5 = 0 := by omega
  have gL5 : carry G 5 = 1 := by
    have h : carry G 5 = (G 4 + carry G 4) / 10 := by rfl
    omega
  have ge4 := entry_growing_balance G E U 4 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge4
  have gB4 : backCarry G U 4 = 0 := by omega
  have gb4 := entry_backward G U 4 hC.outgoing.middle_admissible (by omega)
  have gB5bound := backCarry_bounded G U 5 hC.outgoing.middle_admissible.2.2.1
  have gB5 : backCarry G U 5 = 0 := by omega
  have gb5 := entry_backward G U 5 hC.outgoing.middle_admissible (by omega)
  have hG5small : G 5 ≤ 9 := by omega
  have gL6eq : carry G 6 = (G 5 + carry G 5) / 10 := by rfl
  have ge5 := entry_growing_balance G E U 5 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge5
  have hG5eight : G 5 ≤ 8 := by
    by_contra hn
    have hNine : G 5 = 9 := by omega
    have gl : carry G 6 = 1 := by omega
    omega
  have gL6 : carry G 6 = 0 := by omega
  have hG5 : G 5 = 4 := by omega
  have bb5 := entry_backward B U 5 hC.outgoing.source_admissible (by omega)
  have hB5small : B 5 ≤ 9 := by omega
  have bB6bound := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have bL6eq : carry B 6 = (B 5 + carry B 5) / 10 := by rfl
  have bg5 := entry_ng_balance B G U 5 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg5
  have hB5eight : B 5 ≤ 8 := by
    by_contra hn
    have hNine : B 5 = 9 := by omega
    have bl : carry B 6 = 1 := by omega
    omega
  have bL6 : carry B 6 = 0 := by omega
  have hB5 : B 5 = 1 := by omega
  have hQBound := retained_q_four_next_bound Q Z K hRows.w_admissible
    hRows.w_growth hRows.wz_columns (by omega) hQ4
  have hZ5upper : Z 5 ≤ 11 := hQBound.1
  have z4 := boundary_small_ports Z (K + 1) 4 hRows.z_admissible
    (by omega) (by omega)
  have zL5 : carry Z 5 = 0 := z4.1
  have zb5 := entry_backward Z (K + 1) 5 hRows.z_admissible (by omega)
  have zB6bound := backCarry_bounded Z (K + 1) 6 hRows.z_admissible.2.2.1
  have hZ5lower : 9 ≤ Z 5 := by omega
  have zL6eq : carry Z 6 = (Z 5 + carry Z 5) / 10 := by rfl
  have zy5 := entry_ng_balance Z Y (K + 1) 5 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy5
  have hYCases : Y 5 = 9 ∨ Y 5 ≤ 3 := by
    by_cases hn : Z 5 = 9
    · have zl : carry Z 6 = 0 := by omega
      have zb : backCarry Z (K + 1) 6 = 1 := by omega
      exact Or.inl (by omega)
    · have zl : carry Z 6 = 1 := by omega
      exact Or.inr (by omega)
  have y4 := boundary_large_ports Y (K + 1) 4 hRows.y_admissible
    (by omega) (by omega)
  have yL5 : carry Y 5 = 1 := y4.1
  have yb5 := entry_backward Y (K + 1) 5 hRows.y_admissible (by omega)
  have yB6bound := backCarry_bounded Y (K + 1) 6 hRows.y_admissible.2.2.1
  have yL6eq : carry Y 6 = (Y 5 + carry Y 5) / 10 := by rfl
  have ya5 := entry_ng_balance Y A (K + 1) 5 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya5
  have hA5small : A 5 ≤ 9 := by
    rcases hYCases with hNine | hSmall
    · have yl : carry Y 6 = 1 := by omega
      have yb : backCarry Y (K + 1) 6 = 0 := by omega
      omega
    · have yl : carry Y 6 = 0 := by omega
      omega
  have a4 := boundary_large_ports A V 4 hC.incoming_admissible
    (by omega) (by omega)
  have aL5 : carry A 5 = 1 := a4.1
  have aB4 : backCarry A V 4 = 1 := a4.2
  have hABMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab5 := entry_growing_balance A B V 5 hC.incoming_admissible
    (by decide) hRoom hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab5
  have hA5 : A 5 = 9 := by
    by_contra hn
    have hp := boundary_small_ports A V 5 hC.incoming_admissible
      hRoom (by omega)
    have hl := hp.1
    have hb := hp.2
    omega
  have aL6 : carry A 6 = 1 := by
    have he : carry A 6 = (A 5 + carry A 5) / 10 := by rfl
    omega
  have aB5 : backCarry A V 5 = 0 := by omega
  have aback5 := entry_backward A V 5 hC.incoming_admissible hRoom
  have aB6bound := backCarry_bounded A V 6 hC.incoming_admissible.2.2.1
  have aB6 : backCarry A V 6 = 0 := by omega
  have hY5 : Y 5 = 9 := by
    rcases hYCases with hn | hs
    · exact hn
    · have yl : carry Y 6 = 0 := by omega
      omega
  have yL6 : carry Y 6 = 1 := by omega
  have yB6 : backCarry Y (K + 1) 6 = 0 := by omega
  have hZ5 : Z 5 = 9 := by
    by_contra hn
    have zl : carry Z 6 = 1 := by omega
    omega
  have zL6 : carry Z 6 = 0 := by omega
  have zB6 : backCarry Z (K + 1) 6 = 1 := by omega
  have bB6 : backCarry B U 6 = 1 := by omega
  exact ⟨hZ5, zL6, zB6, hY5, yL6, yB6, hA5, aL6, aB5, aB6,
    hB5, bL6, bB6, hG5, gL6, gB5⟩

/-- Both G6 orientations of the twelve successor contradict the SAME
Q/Z/Y reflected cut. This is an additive source-only result. -/
theorem zero_third_eleven_fourteen_not_twelve
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    E 6 ≠ 12 := by
  intro hE6
  have hHalf := hFirst.half
  have hUV := hC.width
  obtain ⟨hZ5, zL6, zB6, hY5, yL6, yB6, hA5, aL6, aB5, aB6,
    hB5, bL6, bB6, hG5, gL6, gB5⟩ :=
    fourteen_fifth_ancestry P Q Z Y A B G E K V U
      hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack
      hY15 hYBack hA11 hB9 hG9 hE4 hE5
  have ge6 := entry_growing_balance G E U 6 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge6
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have gL7eq : carry G 7 = (G 6 + carry G 6) / 10 := by rfl
  have hG6 : G 6 = 8 ∨ G 6 = 17 := by
    by_cases hs : G 6 ≤ 8
    · have hp := boundary_small_ports G U 6 hC.outgoing.middle_admissible
        (by omega) hs
      have hl := hp.1
      have hb := hp.2
      exact Or.inl (by omega)
    · by_cases hn : G 6 = 9
      · omega
      · have hp := boundary_large_ports G U 6 hC.outgoing.middle_admissible
          (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        exact Or.inr (by omega)
  have bb6 := entry_backward B U 6 hC.outgoing.source_admissible (by omega)
  have bB7bound := backCarry_bounded B U 7 hC.outgoing.source_admissible.2.2.1
  have hB6lower : 9 ≤ B 6 := by omega
  have bL7eq : carry B 7 = (B 6 + carry B 6) / 10 := by rfl
  have bg6 := entry_ng_balance B G U 6 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg6
  have hB6large : 10 ≤ B 6 := by
    by_contra hn
    have hnine : B 6 = 9 := by omega
    have bl : carry B 7 = 0 := by omega
    have bb : backCarry B U 7 = 1 := by omega
    omega
  have bp6 := boundary_large_ports B U 6 hC.outgoing.source_admissible
    (by omega) hB6large
  have bL7 : carry B 7 = 1 := bp6.1
  have hB6 : B 6 = 14 ∨ B 6 = 18 := by omega
  have aback6 := entry_backward A V 6 hC.incoming_admissible (by omega)
  have aB7bound := backCarry_bounded A V 7 hC.incoming_admissible.2.2.1
  have hA6small : A 6 ≤ 9 := by omega
  have hABMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab6 := entry_growing_balance A B V 6 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab6
  have aL7eq : carry A 7 = (A 6 + carry A 6) / 10 := by rfl
  have hA6eight : A 6 ≤ 8 := by
    by_contra hn
    have hnine : A 6 = 9 := by omega
    have al : carry A 7 = 1 := by omega
    omega
  have aL7 : carry A 7 = 0 := by omega
  have hA6 : A 6 = 4 ∨ A 6 = 8 := by omega
  have yback6 := entry_backward Y (K + 1) 6 hRows.y_admissible (by omega)
  have yB7bound := backCarry_bounded Y (K + 1) 7 hRows.y_admissible.2.2.1
  have hY6small : Y 6 ≤ 9 := by omega
  have yL7eq : carry Y 7 = (Y 6 + carry Y 6) / 10 := by rfl
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have hY6eight : Y 6 ≤ 8 := by
    by_contra hn
    have hnine : Y 6 = 9 := by omega
    have yl : carry Y 7 = 1 := by omega
    have yb : backCarry Y (K + 1) 7 = 0 := by omega
    omega
  have yL7 : carry Y 7 = 0 := by omega
  have yB7 : backCarry Y (K + 1) 7 = 1 := by omega
  have hY6 : Y 6 = 1 ∨ Y 6 = 3 := by omega
  have zback6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  have zB7bound := backCarry_bounded Z (K + 1) 7 hRows.z_admissible.2.2.1
  have hZ6lower : 9 ≤ Z 6 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have hZ6large : 10 ≤ Z 6 := by
    by_contra hn
    have hnine : Z 6 = 9 := by omega
    have zl : carry Z 7 = 0 := by omega
    have zb : backCarry Z (K + 1) 7 = 1 := by omega
    omega
  have zp6 := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
    (by omega) hZ6large
  have zL7 : carry Z 7 = 1 := zp6.1
  have zB7 : backCarry Z (K + 1) 7 = 1 := by omega
  have hZ6 : Z 6 = 10 ∨ Z 6 = 11 := by omega
  have hZ7upper := retained_q_four_nine_ten_eleven_bound Q Z K
    hRows.w_admissible hRows.w_growth hRows.wz_columns
    (by omega) hQ4 hZ5 hZ6
  have zback7 := entry_backward Z (K + 1) 7 hRows.z_admissible (by omega)
  have zB8bound := backCarry_bounded Z (K + 1) 8 hRows.z_admissible.2.2.1
  have hZ7lower : 9 ≤ Z 7 := by omega
  have zL8 : carry Z 8 = 1 := by
    have he : carry Z 8 = (Z 7 + carry Z 7) / 10 := by rfl
    omega
  have yback7 := entry_backward Y (K + 1) 7 hRows.y_admissible (by omega)
  have yB8bound := backCarry_bounded Y (K + 1) 8 hRows.y_admissible.2.2.1
  have hY7lower : 9 ≤ Y 7 := by omega
  have zy7 := entry_ng_balance Z Y (K + 1) 7 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy7
  omega

theorem same_supplied_zero_third_eleven_fourteen_not_twelve
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (
(
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1))))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 12 ∨ columnSum e L 6 = 14))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 14)) := by
  have hOld := same_supplied_zero_third_eleven_fourteen_next
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  have hParent := hOld.1
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4 hE5
  have hPriorNext := hOld.2 w K v J hKeep hRows hZero m hFirst
    j k hTail hj hA7 hQ15 hA11 hE4 hE5
  have hBoundary := hParent.1.1.1.1.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hParent.1.1.1.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hArm :
      columnSum y M 4 = 15 ∧ columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      backCarry (columnSum z R) (K + 1) 5 = 1 ∧
      backCarry (columnSum y M) (K + 1) 5 = 0 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2.1,
        hEleven.2.2.2.2.2.1, hEleven.2.2.2.2.2.2⟩
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, _hBalance, _hEmission, _hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hNotTwelve := zero_third_eleven_fourteen_not_twelve
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U hRows hFirst4 hC hVK hIncoming hNine hA7 hBBack
    hProfile.1 hProfile.2.1 hArm.2.2.2.1 hArm.1 hArm.2.2.2.2
    hA11 hArm.2.1 hArm.2.2.1 hE4 hE5
  exact ⟨hPriorNext.1, by
    rcases hPriorNext.2 with hEleven | hTwelve | hFourteen
    · exact Or.inl hEleven
    · exact False.elim (hNotTwelve hTwelve)
    · exact Or.inr hFourteen⟩

#print axioms zero_third_eleven_fourteen_not_twelve
#print axioms same_supplied_zero_third_eleven_fourteen_not_twelve


private theorem fourteen_four_eight_ancestor_impossible
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 7 < K)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (zL6 : carry Z 6 = 0)
    (zB6 : backCarry Z (K + 1) 6 = 1)
    (yL6 : carry Y 6 = 1) (yB6 : backCarry Y (K + 1) 6 = 0)
    (hA6 : A 6 = 4 ∨ A 6 = 8) : False := by
  have yback6 := entry_backward Y (K + 1) 6 hRows.y_admissible (by omega)
  have yB7bound := backCarry_bounded Y (K + 1) 7 hRows.y_admissible.2.2.1
  have hY6small : Y 6 ≤ 9 := by omega
  have yL7eq : carry Y 7 = (Y 6 + carry Y 6) / 10 := by rfl
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have hY6eight : Y 6 ≤ 8 := by
    by_contra hn
    have hnine : Y 6 = 9 := by omega
    have yl : carry Y 7 = 1 := by omega
    have yb : backCarry Y (K + 1) 7 = 0 := by omega
    omega
  have yL7 : carry Y 7 = 0 := by omega
  have yB7 : backCarry Y (K + 1) 7 = 1 := by omega
  have hY6 : Y 6 = 1 ∨ Y 6 = 3 := by omega
  have zback6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  have zB7bound := backCarry_bounded Z (K + 1) 7 hRows.z_admissible.2.2.1
  have hZ6lower : 9 ≤ Z 6 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have hZ6large : 10 ≤ Z 6 := by
    by_contra hn
    have hnine : Z 6 = 9 := by omega
    have zl : carry Z 7 = 0 := by omega
    have zb : backCarry Z (K + 1) 7 = 1 := by omega
    omega
  have zp6 := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
    (by omega) hZ6large
  have zL7 : carry Z 7 = 1 := zp6.1
  have zB7 : backCarry Z (K + 1) 7 = 1 := by omega
  have hZ6 : Z 6 = 10 ∨ Z 6 = 11 := by omega
  have hZ7upper := retained_q_four_nine_ten_eleven_bound Q Z K
    hRows.w_admissible hRows.w_growth hRows.wz_columns
    (by omega) hQ4 hZ5 hZ6
  have zback7 := entry_backward Z (K + 1) 7 hRows.z_admissible (by omega)
  have zB8bound := backCarry_bounded Z (K + 1) 8 hRows.z_admissible.2.2.1
  have hZ7lower : 9 ≤ Z 7 := by omega
  have zL8 : carry Z 8 = 1 := by
    have he : carry Z 8 = (Z 7 + carry Z 7) / 10 := by rfl
    omega
  have yback7 := entry_backward Y (K + 1) 7 hRows.y_admissible (by omega)
  have yB8bound := backCarry_bounded Y (K + 1) 8 hRows.y_admissible.2.2.1
  have hY7lower : 9 ≤ Y 7 := by omega
  have zy7 := entry_ng_balance Z Y (K + 1) 7 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy7
  omega

private theorem retained_q_four_nine_twelve_lower
    (Q Z : Nat → Nat) (K : Nat)
    (hQ : Admissible K Q) (hGrow : carry Q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns Q K i = Z i)
    (hRoom : 7 < K) (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (hZ6 : Z 6 = 12) :
    3 ≤ Z 7 := by
  have hShift4 : Q 4 + carry Q 5 = 1 + 10 * backCarry Q K 4 := by
    rcases hQ4 with hOne | hTen
    · have hp := boundary_small_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz5 := entry_growing_balance Q Z K 5 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz5
  have qB5bound := backCarry_bounded Q K 5 hQ.2.2.1
  have qL5bound := carry_bounded Q K hQ.2.2.1 5 (by omega)
  have qL6eq : carry Q 6 = (Q 5 + carry Q 5) / 10 := by rfl
  have hQ5 : Q 5 = 8 ∨ Q 5 = 17 := by
    by_cases hs : Q 5 ≤ 8
    · have hp := boundary_small_ports Q K 5 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      exact Or.inl (by omega)
    · by_cases hn : Q 5 = 9
      · omega
      · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        exact Or.inr (by omega)
  have hShift5 : Q 5 + carry Q 6 = 8 + 10 * backCarry Q K 5 := by
    rcases hQ5 with hEight | hSeventeen
    · have hp := boundary_small_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz6 := entry_growing_balance Q Z K 6 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz6
  have qB6bound := backCarry_bounded Q K 6 hQ.2.2.1
  have qL6bound := carry_bounded Q K hQ.2.2.1 6 (by omega)
  have qL7eq : carry Q 7 = (Q 6 + carry Q 6) / 10 := by rfl
  have hShift6 : Q 6 + carry Q 7 = 4 + 10 * backCarry Q K 6 := by
    by_cases hs : Q 6 ≤ 8
    · have hp := boundary_small_ports Q K 6 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      omega
    · by_cases hn : Q 6 = 9
      · omega
      · have hp := boundary_large_ports Q K 6 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        omega
  have wz7 := entry_growing_balance Q Z K 7 hQ
    (by decide) hRoom hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz7
  have qL8bound := carry_bounded Q K hQ.2.2.1 8 (by omega)
  by_cases hs : Q 7 ≤ 8
  · have hp := boundary_small_ports Q K 7 hQ hRoom hs
    have hl := hp.1
    have hb := hp.2
    omega
  · by_cases hn : Q 7 = 9
    · omega
    · have hp := boundary_large_ports Q K 7 hQ hRoom (by omega)
      have hl := hp.1
      have hb := hp.2
      omega

private theorem fourteen_y_four_ancestor_impossible
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 7 < K)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (zL6 : carry Z 6 = 0)
    (zB6 : backCarry Z (K + 1) 6 = 1)
    (yL6 : carry Y 6 = 1) (yB6 : backCarry Y (K + 1) 6 = 0)
    (hA6 : A 6 = 9) (aB6 : backCarry A (K + 1) 6 = 0)
    (hY6 : Y 6 = 4) : False := by
  have zback6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  have zB7bound := backCarry_bounded Z (K + 1) 7 hRows.z_admissible.2.2.1
  have hZ6lower : 9 ≤ Z 6 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have hZ6large : 10 ≤ Z 6 := by
    by_contra hn
    have hnine : Z 6 = 9 := by omega
    have zl : carry Z 7 = 0 := by omega
    have zb : backCarry Z (K + 1) 7 = 1 := by omega
    omega
  have zp6 := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
    (by omega) hZ6large
  have zL7 : carry Z 7 = 1 := zp6.1
  have hZ6 : Z 6 = 12 := by omega
  have zB7 : backCarry Z (K + 1) 7 = 0 := by omega
  have hZ7lower := retained_q_four_nine_twelve_lower Q Z K
    hRows.w_admissible hRows.w_growth hRows.wz_columns hRoom hQ4 hZ5 hZ6
  have zback7 := entry_backward Z (K + 1) 7 hRows.z_admissible (by omega)
  have zB8bound := backCarry_bounded Z (K + 1) 8 hRows.z_admissible.2.2.1
  have hZ7upper : Z 7 ≤ 9 := by omega
  have zy7 := entry_ng_balance Z Y (K + 1) 7 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy7
  have hY7lower : 7 ≤ Y 7 := by
    by_cases hs : Z 7 ≤ 8
    · have hp := boundary_small_ports Z (K + 1) 7 hRows.z_admissible
        (by omega) hs
      have hl := hp.1
      omega
    · have hNine : Z 7 = 9 := by omega
      have he : carry Z 8 = (Z 7 + carry Z 7) / 10 := by rfl
      have hl : carry Z 8 = 1 := by omega
      have hb : backCarry Z (K + 1) 8 = 0 := by omega
      omega
  have yp6 := boundary_small_ports Y (K + 1) 6 hRows.y_admissible
    (by omega) (by omega)
  have yL7 : carry Y 7 = 0 := yp6.1
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have yB7 : backCarry Y (K + 1) 7 = 0 := by omega
  have yback7 := entry_backward Y (K + 1) 7 hRows.y_admissible (by omega)
  have yB8bound := backCarry_bounded Y (K + 1) 8 hRows.y_admissible.2.2.1
  have hY7upper : Y 7 ≤ 9 := by omega
  have yL8 : carry Y 8 = 0 := by
    have he : carry Y 8 = (Y 7 + carry Y 7) / 10 := by rfl
    omega
  have ya7 := entry_ng_balance Y A (K + 1) 7 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya7
  have hA7lower : 14 ≤ A 7 := by omega
  have aback6 := entry_backward A (K + 1) 6 hRows.a_admissible (by omega)
  have aB7bound := backCarry_bounded A (K + 1) 7 hRows.a_admissible.2.2.1
  have aB7 : backCarry A (K + 1) 7 = 0 := by omega
  have aback7 := entry_backward A (K + 1) 7 hRows.a_admissible (by omega)
  have aB8bound := backCarry_bounded A (K + 1) 8 hRows.a_admissible.2.2.1
  omega

/-- The surviving eleven/fourteen emissions have the following SAME ancestor cuts.
The Z6=14 orientation is retained explicitly; this does not close the original196 arm. -/
theorem zero_third_eleven_fourteen_ancestor_six
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 4)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hIncoming : IncomingNineCut A V 3) (hNine : NineCut B G U 3)
    (hA7 : A 3 = 7) (hBBack : backCarry B U 4 = 0)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10) (hZ7 : Z 4 = 7)
    (hZBack : backCarry Z (K + 1) 5 = 1)
    (hY15 : Y 4 = 15) (hYBack : backCarry Y (K + 1) 5 = 0)
    (hA11 : A 4 = 11) (hB9 : B 4 = 9) (hG9 : G 4 = 9)
    (hE4 : E 4 = 4) (hE5 : E 5 = 14) :
    (E 6 = 11 → Z 6 = 10 ∧ Y 6 = 1 ∧ A 6 = 3 ∧ B 6 = 13 ∧ G 6 = 7 ∧
      carry Z 7 = 1 ∧ backCarry Z (K + 1) 7 = 1 ∧
      carry Y 7 = 0 ∧ backCarry Y (K + 1) 7 = 0 ∧
      carry A 7 = 0 ∧ carry B 7 = 1 ∧ backCarry B U 7 = 1 ∧
      carry G 7 = 0 ∧ backCarry G U 6 = 0) ∧
    (E 6 = 14 → Y 6 = 9 ∧ A 6 = 9 ∧ B 6 = 9 ∧ G 6 = 9 ∧
      ((Z 6 = 9 ∧ carry Z 7 = 0) ∨ (Z 6 = 14 ∧ carry Z 7 = 1)) ∧
      backCarry Z (K + 1) 7 = 1 ∧
      carry Y 7 = 1 ∧ backCarry Y (K + 1) 7 = 0 ∧
      carry A 7 = 1 ∧ backCarry A V 7 = 0 ∧
      carry B 7 = 0 ∧ backCarry B U 7 = 1 ∧
      carry G 7 = 0 ∧ backCarry G U 6 = 1 ∧ backCarry G U 7 = 1) := by
  have hHalf := hFirst.half
  have hUV := hC.width
  have hRoom : 7 < K := by omega
  obtain ⟨hZ5, zL6, zB6, _hY5, yL6, yB6, hA5, aL6, aB5, aB6,
    _hB5, bL6, bB6, hG5, gL6, gB5⟩ :=
    fourteen_fifth_ancestry P Q Z Y A B G E K V U
      hRows hFirst hC hVK hIncoming hNine hA7 hBBack hQ4 hZ7 hZBack
      hY15 hYBack hA11 hB9 hG9 hE4 hE5
  have ge6 := entry_growing_balance G E U 6 hC.outgoing.middle_admissible
    (by decide) (by omega) hC.outgoing.middle_growing hC.outgoing.middle_columns
  simp only [Nat.reduceSub, Nat.reduceAdd] at ge6
  have gB6bound := backCarry_bounded G U 6 hC.outgoing.middle_admissible.2.2.1
  have hG6bound := hC.outgoing.middle_admissible.2.2.1 6 (by omega)
  have gL7eq : carry G 7 = (G 6 + carry G 6) / 10 := by rfl
  have bb6 := entry_backward B U 6 hC.outgoing.source_admissible (by omega)
  have bB7bound := backCarry_bounded B U 7 hC.outgoing.source_admissible.2.2.1
  have hB6lower : 9 ≤ B 6 := by omega
  have bL7eq : carry B 7 = (B 6 + carry B 6) / 10 := by rfl
  have bg6 := entry_ng_balance B G U 6 hC.outgoing.source_admissible
    (by omega) hC.outgoing.source_nongrowing hC.outgoing.source_columns
  simp only [Nat.reduceAdd] at bg6
  have aback6 := entry_backward A V 6 hC.incoming_admissible (by omega)
  have aB7bound := backCarry_bounded A V 7 hC.incoming_admissible.2.2.1
  have hA6small : A 6 ≤ 9 := by omega
  have hABMap : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have ab6 := entry_growing_balance A B V 6 hC.incoming_admissible
    (by decide) (by omega) hC.incoming_growing hABMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at ab6
  have aL7eq : carry A 7 = (A 6 + carry A 6) / 10 := by rfl
  have yback6 := entry_backward Y (K + 1) 6 hRows.y_admissible (by omega)
  have yB7bound := backCarry_bounded Y (K + 1) 7 hRows.y_admissible.2.2.1
  have hY6small : Y 6 ≤ 9 := by omega
  have yL7eq : carry Y 7 = (Y 6 + carry Y 6) / 10 := by rfl
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have zback6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  have zB7bound := backCarry_bounded Z (K + 1) 7 hRows.z_admissible.2.2.1
  have hZ6lower : 9 ≤ Z 6 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  constructor
  · intro hE6
    have hG6 : G 6 = 7 ∨ G 6 = 16 := by
      by_cases hs : G 6 ≤ 8
      · have hp := boundary_small_ports G U 6 hC.outgoing.middle_admissible
          (by omega) hs
        have hl := hp.1
        have hb := hp.2
        exact Or.inl (by omega)
      · by_cases hn : G 6 = 9
        · omega
        · have hp := boundary_large_ports G U 6 hC.outgoing.middle_admissible
            (by omega) (by omega)
          have hl := hp.1
          have hb := hp.2
          exact Or.inr (by omega)
    have hB6large : 10 ≤ B 6 := by
      by_contra hn
      have hnine : B 6 = 9 := by omega
      have bl : carry B 7 = 0 := by omega
      have bb : backCarry B U 7 = 1 := by omega
      omega
    have bp6 := boundary_large_ports B U 6 hC.outgoing.source_admissible
      (by omega) hB6large
    have bL7 : carry B 7 = 1 := bp6.1
    have hB6 : B 6 = 13 ∨ B 6 = 18 := by omega
    have hA6eight : A 6 ≤ 8 := by
      by_contra hn
      have hnine : A 6 = 9 := by omega
      have al : carry A 7 = 1 := by omega
      omega
    have aL7 : carry A 7 = 0 := by omega
    have hA6cases : A 6 = 3 ∨ A 6 = 8 := by omega
    have hA6 : A 6 = 3 := by
      rcases hA6cases with hThree | hEight
      · exact hThree
      · exact False.elim (fourteen_four_eight_ancestor_impossible
          P Q Z Y A K hRows hRoom hQ4 hZ5 zL6 zB6 yL6 yB6
          (Or.inr hEight))
    have hB13 : B 6 = 13 := by omega
    have hG7 : G 6 = 7 := by omega
    have bB7 : backCarry B U 7 = 1 := by omega
    have gp6 := boundary_small_ports G U 6 hC.outgoing.middle_admissible
      (by omega) (by omega)
    have gL7 : carry G 7 = 0 := gp6.1
    have gB6 : backCarry G U 6 = 0 := gp6.2
    have hY6eight : Y 6 ≤ 8 := by
      by_contra hn
      have hnine : Y 6 = 9 := by omega
      have yl : carry Y 7 = 1 := by omega
      have yb : backCarry Y (K + 1) 7 = 0 := by omega
      omega
    have yL7 : carry Y 7 = 0 := by omega
    have hY6 : Y 6 = 1 := by omega
    have yB7 : backCarry Y (K + 1) 7 = 0 := by omega
    have hZ6large : 10 ≤ Z 6 := by
      by_contra hn
      have hnine : Z 6 = 9 := by omega
      have zl : carry Z 7 = 0 := by omega
      have zb : backCarry Z (K + 1) 7 = 1 := by omega
      omega
    have zp6 := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
      (by omega) hZ6large
    have zL7 : carry Z 7 = 1 := zp6.1
    have hZ6 : Z 6 = 10 := by omega
    have zB7 : backCarry Z (K + 1) 7 = 1 := by omega
    exact ⟨hZ6, hY6, hA6, hB13, hG7, zL7, zB7, yL7, yB7,
      aL7, bL7, bB7, gL7, gB6⟩
  · intro hE6
    have hG6 : G 6 = 9 := by
      by_cases hs : G 6 ≤ 8
      · have hp := boundary_small_ports G U 6 hC.outgoing.middle_admissible
          (by omega) hs
        have hl := hp.1
        have hb := hp.2
        omega
      · by_cases hn : G 6 = 9
        · exact hn
        · have hp := boundary_large_ports G U 6 hC.outgoing.middle_admissible
            (by omega) (by omega)
          have hl := hp.1
          have hb := hp.2
          omega
    have gL7 : carry G 7 = 0 := by omega
    have gB6 : backCarry G U 6 = 1 := by omega
    have gb6 := entry_backward G U 6 hC.outgoing.middle_admissible (by omega)
    have gB7bound := backCarry_bounded G U 7 hC.outgoing.middle_admissible.2.2.1
    have gB7 : backCarry G U 7 = 1 := by omega
    have hBCases : B 6 = 9 ∨ B 6 = 14 := by
      by_cases hn : B 6 = 9
      · exact Or.inl hn
      · have hp := boundary_large_ports B U 6 hC.outgoing.source_admissible
          (by omega) (by omega)
        have hl := hp.1
        exact Or.inr (by omega)
    have hA6 : A 6 = 9 := by
      by_contra hn
      have hs : A 6 ≤ 8 := by omega
      have al : carry A 7 = 0 := by omega
      have hFour : A 6 = 4 := by omega
      exact fourteen_four_eight_ancestor_impossible
        P Q Z Y A K hRows hRoom hQ4 hZ5 zL6 zB6 yL6 yB6
        (Or.inl hFour)
    have aL7 : carry A 7 = 1 := by omega
    have aB7 : backCarry A V 7 = 0 := by omega
    have hB6 : B 6 = 9 := by omega
    have bL7 : carry B 7 = 0 := by omega
    have bB7 : backCarry B U 7 = 1 := by omega
    have hYCases : Y 6 = 9 ∨ Y 6 = 4 := by
      by_cases hn : Y 6 = 9
      · exact Or.inl hn
      · have hs : Y 6 ≤ 8 := by omega
        have yl : carry Y 7 = 0 := by omega
        exact Or.inr (by omega)
    have hY6 : Y 6 = 9 := by
      rcases hYCases with hNine | hFour
      · exact hNine
      · have aB6' : backCarry A (K + 1) 6 = 0 := by
          simpa only [hVK] using aB6
        exact False.elim (fourteen_y_four_ancestor_impossible
          P Q Z Y A K hRows hRoom hQ4 hZ5 zL6 zB6 yL6 yB6 hA6 aB6' hFour)
    have yL7 : carry Y 7 = 1 := by omega
    have yB7 : backCarry Y (K + 1) 7 = 0 := by omega
    have hZCases :
        (Z 6 = 9 ∧ carry Z 7 = 0) ∨ (Z 6 = 14 ∧ carry Z 7 = 1) := by
      by_cases hn : Z 6 = 9
      · exact Or.inl ⟨hn, by omega⟩
      · have hp := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
          (by omega) (by omega)
        have hl := hp.1
        exact Or.inr ⟨by omega, hl⟩
    have zB7 : backCarry Z (K + 1) 7 = 1 := by
      rcases hZCases with hNine | hFourteen
      · have hz := hNine.1
        have hl := hNine.2
        omega
      · have hz := hFourteen.1
        have hl := hFourteen.2
        omega
    exact ⟨hY6, hA6, hB6, hG6, hZCases, zB7, yL7, yB7,
      aL7, aB7, bL7, bB7, gL7, gB6, gB7⟩

theorem same_supplied_zero_third_eleven_fourteen_ancestor_six
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    (
(
(
    (
    (
    ((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
        4 ≤ m ∧
        (columnSum w K 3 = 6 → 5 ≤ m) ∧
        (∀ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M)
            (columnSum z R) V U j k →
          j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 → m = 4))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum w K 4 = 1 ∨ columnSum w K 4 = 10) ∧ columnSum z R 4 = 7 ∧
          ((columnSum y M 4 = 14 ∧ columnSum x V 4 = 10 ∧
            columnSum b U 4 = 8 ∧ columnSum g W 4 = 17 ∧ columnSum e L 4 = 13 ∧
            backCarry (columnSum z R) (K + 1) 5 = 0 ∧
            backCarry (columnSum y M) (K + 1) 5 = 1 ∧
            backCarry (columnSum e L) (U + 1) 5 = 0) ∨
           (columnSum y M 4 = 15 ∧ columnSum x V 4 = 11 ∧
            columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
            (columnSum e L 4 = 4 ∨ columnSum e L 4 = 5) ∧
            backCarry (columnSum z R) (K + 1) 5 = 1 ∧
            backCarry (columnSum y M) (K + 1) 5 = 0)))) ∧

    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        (columnSum x V 4 = 10 →
          UpperTenNext (columnSum g W) (columnSum e L) (U + 1)) ∧
        (columnSum x V 4 = 11 →
          UpperElevenNext (columnSum x V) (columnSum e L) (U + 1)))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 10 → columnSum e L 5 = 8 →
        10 ≤ K ∧ 6 < V ∧ columnSum b U 5 = 4 ∧
          (columnSum x V 5 = 3 ∨ columnSum x V 5 = 12) ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 1 ∧
          columnSum b U 6 = 9 ∧ columnSum g W 6 = 9 ∧ columnSum e L 6 = 0 ∧
          row1 (columnSum e L) (U + 1) 6 = backCarry (columnSum e L) (U + 1) 7 ∧
          row2 (columnSum e L) (U + 1) 6 =
            1 + 2 * backCarry (columnSum e L) (U + 1) 7 +
              backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          row3 (columnSum e L) (U + 1) 6 =
            3 + 4 * backCarry (columnSum e L) (U + 1) 7 +
              2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
              backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ∧
          4 * backCarry (columnSum e L) (U + 1) 7 +
            2 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 +
            backCarry (row2 (columnSum e L) (U + 1)) (U + 1) 7 ≤ 6 ∧
          NineCut (columnSum b U) (columnSum g W) U 7 ∧
          TripleLowCut (columnSum e L) (U + 1) 7)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 13 ∧ columnSum e L 5 ≠ 16)) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 9 →
        columnSum x V 5 = 2 ∧ columnSum b U 5 = 4 ∧ columnSum g W 5 = 9 ∧
          columnSum y M 5 = 0 ∧ columnSum z R 5 = 10 ∧
          carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
          carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 0 ∧
          carry (columnSum g W) 6 = 1 ∧ backCarry (columnSum g W) U 6 = 0 ∧
          carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 1 ∧
          carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
          ((columnSum w K 4 = 1 ∧ columnSum w K 5 = 9 ∧
            carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
           (columnSum w K 5 = 18 ∧ carry (columnSum w K) 6 = 1)))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        columnSum e L 5 ≠ 9 ∧
          (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨
           columnSum e L 5 = 17 ∨ columnSum e L 5 = 18))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 →
        (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
        (columnSum e L 5 = 18 →
    (columnSum e L) 5 = 18 ∧ (columnSum x V) 5 = 1 ∧ (columnSum b U) 5 = 3 ∧ (columnSum g W) 5 = 8 ∧ (columnSum y M) 5 = 0 ∧ (columnSum z R) 5 = 10 ∧
      carry (columnSum x V) 6 = 0 ∧ backCarry (columnSum x V) V 5 = 0 ∧
      carry (columnSum b U) 6 = 0 ∧ backCarry (columnSum b U) U 6 = 1 ∧
      carry (columnSum g W) 6 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
      carry (columnSum y M) 6 = 0 ∧ backCarry (columnSum y M) (K + 1) 6 = 0 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
      (columnSum z R) 6 = 9 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 18 ∧ (columnSum b U) 6 = 10 ∧ (columnSum g W) 6 = 1 ∧ (columnSum e L) 6 = 9 ∧
      backCarry (columnSum b U) U 7 = 1 ∧ backCarry (columnSum e L) (U + 1) 6 = 0 ∧
      backCarry (columnSum e L) (U + 1) 7 = 0 ∧ carry (columnSum e L) 7 = 1 ∧
      row1 (columnSum e L) (U + 1) 6 = 9 ∧
      row2 (columnSum e L) (U + 1) 6 + 9 * backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 6 = 9 ∧
      (((columnSum w K) 4 = 1 ∧ (columnSum w K) 5 = 9 ∧ carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
       ((columnSum w K) 5 = 18 ∧ carry (columnSum w K) 6 = 1))))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 12 ∨ columnSum e L 6 = 14))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        backCarry (columnSum e L) (U + 1) 6 = 1 ∧
          (columnSum e L 6 = 11 ∨ columnSum e L 6 = 14))
    ) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ m, FirstHighCut (columnSum v J) K 3 m →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum x V 4 = 11 → columnSum e L 4 = 4 → columnSum e L 5 = 14 →
        ((columnSum e L 6 = 11 ∧ (columnSum z R) 6 = 10 ∧ (columnSum y M) 6 = 1 ∧ (columnSum x V) 6 = 3 ∧ (columnSum b U) 6 = 13 ∧ (columnSum g W) 6 = 7 ∧
      carry (columnSum z R) 7 = 1 ∧ backCarry (columnSum z R) (K + 1) 7 = 1 ∧
      carry (columnSum y M) 7 = 0 ∧ backCarry (columnSum y M) (K + 1) 7 = 0 ∧
      carry (columnSum x V) 7 = 0 ∧ carry (columnSum b U) 7 = 1 ∧ backCarry (columnSum b U) U 7 = 1 ∧
      carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0) ∨
         (columnSum e L 6 = 14 ∧ (columnSum y M) 6 = 9 ∧ (columnSum x V) 6 = 9 ∧ (columnSum b U) 6 = 9 ∧ (columnSum g W) 6 = 9 ∧
      (((columnSum z R) 6 = 9 ∧ carry (columnSum z R) 7 = 0) ∨ ((columnSum z R) 6 = 14 ∧ carry (columnSum z R) 7 = 1)) ∧
      backCarry (columnSum z R) (K + 1) 7 = 1 ∧
      carry (columnSum y M) 7 = 1 ∧ backCarry (columnSum y M) (K + 1) 7 = 0 ∧
      carry (columnSum x V) 7 = 1 ∧ backCarry (columnSum x V) V 7 = 0 ∧
      carry (columnSum b U) 7 = 0 ∧ backCarry (columnSum b U) U 7 = 1 ∧
      carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 1 ∧ backCarry (columnSum g W) U 7 = 1))) := by
  have hOld := same_supplied_zero_third_eleven_fourteen_not_twelve
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hUV : U = V + 1 := hp.1.1.1
  have hGrowth : carry (columnSum x V) V = 1 := hp.1.1.2.2.1
  have hC := actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hUV hGrowth
  have hParent := hOld.1.1
  refine ⟨hOld, ?_⟩
  intro w K v J hKeep hRows hZero m hFirst j k hTail hj hA7 hQ15 hA11 hE4 hE5
  have hPriorNext := hOld.2 w K v J hKeep hRows hZero m hFirst
    j k hTail hj hA7 hQ15 hA11 hE4 hE5
  have hBoundary := hParent.1.1.1.1.1.1.1.2 w K v J hKeep hRows hZero m hFirst
  have hm : m = 4 := hBoundary.2.2 j k hTail hj hA7 hQ15
  have hFirst4 : FirstHighCut (columnSum v J) K 3 4 := by
    simpa only [hm] using hFirst
  subst j
  have hProfile := hParent.1.1.1.1.1.1.2 w K v J hKeep hRows hZero
    3 k hTail rfl hA7 hQ15
  have hArm :
      columnSum y M 4 = 15 ∧ columnSum b U 4 = 9 ∧ columnSum g W 4 = 9 ∧
      backCarry (columnSum z R) (K + 1) 5 = 1 ∧
      backCarry (columnSum y M) (K + 1) 5 = 0 := by
    rcases hProfile.2.2 with hTen | hEleven
    · have hA10 := hTen.2.1
      omega
    · exact ⟨hEleven.1, hEleven.2.2.1, hEleven.2.2.2.1,
        hEleven.2.2.2.2.2.1, hEleven.2.2.2.2.2.2⟩
  obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9, _hv, _hVW,
    _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩ := hKeep
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hng0 := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  obtain ⟨_hj, _hju, _hleft, _hBband, _hEband, hNine, _hExit,
    _hjk, _hk, _hhalf, _hlarge, _hAband, hIncoming, _hA4, _hA8,
    _hAnext, _hB, _hBalance, _hEmission, _hTriple, _hLowBand,
    _hGuard, _hNotSix, hNotSeven, _hRest⟩ := hTail
  have hBbit := backCarry_bounded (columnSum b U) U 4
    hC.outgoing.source_admissible.2.2.1
  have hBnotOne : backCarry (columnSum b U) U 4 ≠ 1 := by
    intro hOne
    exact hNotSeven ⟨hA7, hOne⟩
  have hBBack : backCarry (columnSum b U) U 4 = 0 := by omega
  have hCases := zero_third_eleven_fourteen_ancestor_six
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U hRows hFirst4 hC hVK hIncoming hNine hA7 hBBack
    hProfile.1 hProfile.2.1 hArm.2.2.2.1 hArm.1 hArm.2.2.2.2
    hA11 hArm.2.1 hArm.2.2.1 hE4 hE5
  rcases hPriorNext.2 with hEleven | hFourteen
  · exact Or.inl ⟨hEleven, hCases.1 hEleven⟩
  · exact Or.inr ⟨hFourteen, hCases.2 hFourteen⟩

#print axioms zero_third_eleven_fourteen_ancestor_six
#print axioms same_supplied_zero_third_eleven_fourteen_ancestor_six

end Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
