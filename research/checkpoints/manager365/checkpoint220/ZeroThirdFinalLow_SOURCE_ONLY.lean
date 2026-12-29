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

#print axioms actual_final_low_context
#print axioms odd_zero_ports_force_eighteen_band
#print axioms odd_zero_ports_terminal_gap
#print axioms same_supplied_zero_third_final_low
#print axioms OriginalZeroThirdFinalLow
#print axioms Direct196Nongrowth.KFourUnitFourMiddleTerminalCore.nongrowing_eighteen_band
#print axioms Direct196Nongrowth.KFourUnitFourMiddleTerminalCore.no_long_eighteen_band
#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix
#print axioms Direct196Nongrowth.KFourUnitFourEarlierHighActual.same_supplied_earlier_high

end Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
