import P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

/-!
The complementary small-Z / low-current-source branch on the SAME rows.
The r=3 prefix is retained; r=4 is excluded by the inherited image equation.
Both high predecessor values 10 and 11 remain explicit.
SOURCE_ONLY_UNCOMPILED. No original196 occurrence or order closure.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

set_option autoImplicit false
set_option Elab.async false

/-- Arguments: image, source, incoming carry, outgoing carry, reflected
outer carry. The reflected inner carry is zero. -/
def SmallZeroInnerPredecessorRows
    (p s low nextCarry back : Nat) : Prop :=
  (p = 0 ∧ s = 0 ∧ low = 0 ∧ nextCarry = 0 ∧ back = 0) ∨
  (p = 2 ∧ s = 1 ∧ low = 0 ∧ nextCarry = 0 ∧ back = 0) ∨
  (p = 0 ∧ s = 10 ∧ low = 0 ∧ nextCarry = 1 ∧ back = 1) ∨
  (p = 2 ∧ s = 11 ∧ low = 0 ∧ nextCarry = 1 ∧ back = 1)

/-- Apply the existing physical LowImagePorts alternatives. -/
theorem low_image_small_even_inner_zero
    (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hInner : backCarry S K (i + 1) = 0)
    (hSmall : P i = 0 ∨ P i = 2) :
    carry S i = 0 ∧
      SmallZeroInnerPredecessorRows (P i) (S i) (carry S i)
        (carry S (i + 1)) (backCarry S K i) := by
  rcases h with ⟨hLow, _hNext, _hBack, _hInnerBound, hCases⟩
  unfold SmallZeroInnerPredecessorRows
  rcases hCases with hSmallCase | hNine | hHigh
  · rcases hSmallCase with ⟨_hs, hn, hb, he⟩
    rcases hSmall with hp0 | hp2
    · have hs0 : S i = 0 := by omega
      have hl0 : carry S i = 0 := by omega
      exact ⟨hl0, Or.inl ⟨hp0, hs0, hl0, hn, hb⟩⟩
    · have hs1 : S i = 1 := by omega
      have hl0 : carry S i = 0 := by omega
      exact ⟨hl0, Or.inr (Or.inl ⟨hp2, hs1, hl0, hn, hb⟩)⟩
  · rcases hNine with ⟨_hs, h01 | h10 | h11⟩
    · have hi := h01.2.1
      omega
    · have hp := h10.2.2.2.2
      rcases hSmall with hp0 | hp2 <;> omega
    · have hi := h11.2.1
      omega
  · rcases hHigh with ⟨_hs10, _hs14, hn, hb, he⟩
    rcases hSmall with hp0 | hp2
    · have hs10 : S i = 10 := by omega
      have hl0 : carry S i = 0 := by omega
      exact ⟨hl0, Or.inr (Or.inr (Or.inl ⟨hp0, hs10, hl0, hn, hb⟩))⟩
    · have hs11 : S i = 11 := by omega
      have hl0 : carry S i = 0 := by omega
      exact ⟨hl0, Or.inr (Or.inr (Or.inr ⟨hp2, hs11, hl0, hn, hb⟩))⟩

/-- Preserve the complete exit. A high predecessor forces an earlier
first reignition after reset4, except for the explicit r=3 boundary. -/
def SmallZLowSourceRefinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) : Prop :=
  ClassifiedExit S P Q Z Y A K m j r ∧
  Z r ≤ 7 ∧ S r ≤ 4 ∧
  backCarry S K r = 0 ∧ carry S (r + 1) = 0 ∧
  P r = 2 * S r + carry S r + backCarry S K (r + 1) ∧
  carry S (r - 1) = 0 ∧
  SmallZeroInnerPredecessorRows (P (r - 1)) (S (r - 1))
    (carry S (r - 1)) (carry S r) (backCarry S K (r - 1)) ∧
  r ≠ 4 ∧ (r = 3 ∨ 5 ≤ r) ∧
  (10 ≤ S (r - 1) →
    r = 3 ∨ ∃ q, FirstSourceReignition S P K r q ∧ q < r)

/-- Reuse the original source/reset/image premises and the existing
six-family small-Z predecessor restriction. -/
theorem small_z_low_source_refinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hLowSource : S r ≤ 4) :
    SmallZLowSourceRefinement S P Q Z Y A K m j r := by
  have hClass0 := hClass
  have hPrevious := small_z_previous_image S P Q Z Y A K m j r
    hClass hSmall
  rcases hClass with ⟨_hrj, hrm, hExit, _hColumn, _hEdge, _hFamily,
    hSource, _hMatched, _hRange, _hPreviousRows, _hBefore, _hAt,
    _hFourteen, _hFar, _hLarge⟩
  have hr3 := hExit.start
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have hPSmall : ∀ i, i ≤ r → P i ≤ 9 := by
    intro i hir
    exact hFirst.before i (by omega)
  have hCurrent :
      carry S (r + 1) = 0 ∧ backCarry S K r = 0 ∧
      P r = 2 * S r + carry S r + backCarry S K (r + 1) := by
    rcases hSource with ⟨_hl, _hn, _hb, _hi, hCases⟩
    rcases hCases with hLow | hNine | hHigh
    · rcases hLow with ⟨_hs, hn, hb, he⟩
      exact ⟨hn, hb, he⟩
    · have hs := hNine.1
      omega
    · have hs := hHigh.1
      omega
  have hIndex : r - 1 + 1 = r := by omega
  have hPredPorts := nongrowing_low_image_ports S P K (r - 1)
    hS hNG (by omega) (hSP (r - 1) (by omega))
    (hPSmall (r - 1) (by omega))
  have hPred := low_image_small_even_inner_zero S P K (r - 1)
    hPredPorts (by simpa only [hIndex] using hCurrent.2.1) hPrevious
  rw [hIndex] at hPred
  have hNotFour : r ≠ 4 := by
    intro hr4
    have hBack4 := hCurrent.2.1
    have hPrevious3 := hPrevious
    rw [hr4] at hBack4 hPrevious3
    simp only [Nat.reduceSub] at hPrevious3
    rcases hPrevious3 with hp0 | hp2 <;> omega
  have hRange : r = 3 ∨ 5 ≤ r := by omega
  have hEarlier : 10 ≤ S (r - 1) →
      r = 3 ∨ ∃ q, FirstSourceReignition S P K r q ∧ q < r := by
    intro hPreviousHigh
    by_cases hrThree : r = 3
    · exact Or.inl hrThree
    · have hr5 : 5 ≤ r := by omega
      obtain ⟨q, hRe⟩ := first_reignition_exists S P K r
        hS hNG hSP hrK hPSmall hReset
        ⟨r - 1, by omega, by omega, hPreviousHigh⟩
      have hqr : q ≤ r := hRe.2.1
      have hqHigh : 10 ≤ S q := hRe.2.2.1
      have hStrict : q < r := by
        by_cases hlt : q < r
        · exact hlt
        · have heq : q = r := by omega
          rw [heq] at hqHigh
          omega
      exact Or.inr ⟨q, hRe, hStrict⟩
  exact ⟨hClass0, hSmall, hLowSource, hCurrent.2.1, hCurrent.1,
    hCurrent.2.2, hPred.1, hPred.2, hNotFour, hRange, hEarlier⟩

/-- The literal ancestry selects the r=3 predecessor row; it does not
exclude that boundary. S11 cannot be that predecessor, so S11 always
supplies an earlier first reignition after reset4. -/
theorem small_z_low_source_ancestral_boundary
    (S P Q Z Y A v : Nat → Nat) (K m j r : Nat)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m j r)
    (hPorts : SixNineZeroPorts S v K) :
    (r = 3 →
      P 2 = 0 ∧ S 2 = 10 ∧ carry S 2 = 0 ∧ carry S 3 = 1 ∧
        backCarry S K 2 = 1) ∧
    (S (r - 1) = 11 →
      5 ≤ r ∧ ∃ q, FirstSourceReignition S P K r q ∧ q < r) := by
  rcases hRef with ⟨_hClass, _hSmall, _hLowSource, _hBack, _hNext,
    _hImage, _hPreviousLow, hRows, _hNotFour, hRange, hEarlier⟩
  constructor
  · intro hr3
    have hCases := hRows
    rw [hr3] at hCases
    simp only [Nat.reduceSub] at hCases
    have hThird := hPorts.third
    have hBack2 : backCarry S K 2 = 1 := by
      simpa only [backCarry] using hPorts.back2
    rcases hCases with h0 | h1 | h10 | h11
    · have hs0 := h0.2.1
      omega
    · have hs1 := h1.2.1
      omega
    · exact ⟨h10.1, hThird, hPorts.low2, hPorts.low3, hBack2⟩
    · have hs11 := h11.2.1
      omega
  · intro hEleven
    have hNotThree : r ≠ 3 := by
      intro hr3
      rw [hr3] at hEleven
      simp only [Nat.reduceSub] at hEleven
      have hThird := hPorts.third
      omega
    have hr5 : 5 ≤ r := by
      rcases hRange with hThree | hFive
      · exact False.elim (hNotThree hThree)
      · exact hFive
    rcases hEarlier (by omega) with hThree | hRe
    · exact False.elim (hNotThree hThree)
    · exact ⟨hr5, hRe⟩

#print axioms SmallZeroInnerPredecessorRows
#print axioms low_image_small_even_inner_zero
#print axioms SmallZLowSourceRefinement
#print axioms small_z_low_source_refinement
#print axioms small_z_low_source_ancestral_boundary

/-- Preserve the low-source refinement. Every supplied first reignition
strictly before the SAME r receives the existing full refinement and
pulse alternative. Only the S11 predecessor gains the two-column gap. -/
def SmallZLowSourcePulseRefinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) : Prop :=
  SmallZLowSourceRefinement S P Q Z Y A K m j r ∧
  ∀ q, FirstSourceReignition S P K r q → q < r →
    ReignitionRefinement S P Q Z Y A K m j r q ∧
    SourcePulseAlternative S P K r q ∧
    (S (r - 1) = 11 → q + 2 ≤ r)

/-- Reuse the supplied-q bridge and the bounded pulse. S10 may still
have q=r-1. No new post-return band or original caller premise occurs. -/
theorem small_z_low_source_pulse_refinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hLowSource : S r ≤ 4) :
    SmallZLowSourcePulseRefinement S P Q Z Y A K m j r := by
  have hBase := small_z_low_source_refinement S P Q Z Y A K m j r
    hS hNG hSP hReset hStart hFirst hClass hSmall hLowSource
  refine ⟨hBase, ?_⟩
  intro q hRe hqr
  have hFull := reignition_refinement_before_exit S P Q Z Y A K m j r q
    hS hNG hSP hStart hRows hFirst hInitial hBand hClass hRe hqr
  have hPulse := reignition_before_exit_returns S P Q Z Y A K m j r q
    hS hNG hSP hRows hFirst hFull hqr
  have hNotEleven : S q ≠ 11 := by
    intro hEleven
    have hBefore :
        ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
          (samePrefixCut P Q Z Y K (q + 1))
          (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1)) := by
      rcases hFull with ⟨_hClass, _hRe, _hPrefix, _hEdge, _hBack,
        _hEven, _hFour, _hFive, hBefore, _hAt⟩
      exact (hBefore hqr).2
    rcases hBefore with h0 | h1 | h2 | h3
    · have hs := h0.2.1
      omega
    · have hs := h1.2.1
      omega
    · have hs := h2.2.1
      omega
    · have hs := h3.2.1
      omega
  have hGap : S (r - 1) = 11 → q + 2 ≤ r := by
    intro hEleven
    by_cases hTwo : q + 2 ≤ r
    · exact hTwo
    · have hPrevious : r - 1 = q := by omega
      rw [hPrevious] at hEleven
      exact False.elim (hNotEleven hEleven)
  exact ⟨hFull, hPulse, hGap⟩

#print axioms SmallZLowSourcePulseRefinement
#print axioms small_z_low_source_pulse_refinement

/-- The Foundation carry transition, expressed at its actual reflected
cut. This wrapper only exposes the four bounded physical ports. -/
private theorem r3_physical_step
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

private theorem r3_nongrowing_balance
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

private theorem r3_growing_balance
    (q z : Nat → Nat) (K i : Nat)
    (hq : Admissible K q) (hg : carry q K = 1)
    (hMap : ∀ s, s < K + 1 → nextColumns q K s = z s)
    (hi0 : 0 < i) (hi : i < K) :
    z i + 10 * (carry q (i + 1) + backCarry q K (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q K i := by
  have h := next_column_overflow_interior q K i hi0 hi hq.2.2.2.1 hg
  rw [hMap i (by omega)] at h
  have ix : K - (i - 1) = K - i + 1 := by omega
  simpa only [backCarry, ix] using h

/-- The literal r=3 ancestry and the classified pre-departure exit
determine these two correlated states; no reflected bit is selected. -/
private theorem r3_before_ports
    (S P Q Z Y A v : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m j 3)
    (hPorts : SixNineZeroPorts S v K) (hBefore : 3 < j) :
    9 ≤ K ∧ Z 3 = 6 ∧ Y 3 = 14 ∧ A 3 = 9 ∧
    carry S 4 = 0 ∧ backCarry S K 4 = 0 ∧
    carry Z 4 = 0 ∧ backCarry Z (K + 1) 4 = 1 ∧
    carry Y 4 = 1 ∧ backCarry Y (K + 1) 4 = 1 ∧
    ((S 3 = 1 ∧ P 3 = 3 ∧ Q 3 = 6 ∧
        backCarry P K 4 = 0 ∧ carry Q 4 = 0 ∧ backCarry Q K 3 = 0) ∨
      (S 3 = 3 ∧ P 3 = 7 ∧ Q 3 = 15 ∧
        backCarry P K 4 = 1 ∧ carry Q 4 = 1 ∧ backCarry Q K 3 = 1)) := by
  have hBoundary := small_z_low_source_ancestral_boundary
    S P Q Z Y A v K m j 3 hRef hPorts
  have hP2 : P 2 = 0 := (hBoundary.1 rfl).1
  rcases hRef with ⟨hClass, _hSmall, _hLowSource, _hSB3, hSL4,
    hSP3, _hPreviousLow, _hPrevious, _hNotFour, _hRange, _hEarlier⟩
  rcases hClass with ⟨_hrj, hrm, _hExit, hColumn, _hEdge, hFamily,
    hSource, _hMatched, _hSourceRange, hPrevious, hPre, _hAt,
    hFourteen, _hFar, _hLarge⟩
  have hK : 9 ≤ K := by have hh := hFirst.half; omega
  have hQ2 : Q 2 = 0 := by
    change (Q 2 = 0 ∧ P 2 = 0) ∨
      (Q 2 = 4 ∧ P 2 = 2) ∨ (Q 2 = 18 ∧ P 2 = 9) at hPrevious
    rcases hPrevious with h0 | h4 | h18
    · exact h0.1
    · have hp := h4.2
      omega
    · have hp := h18.2
      omega
  have hY3 : Y 3 = 14 := (hPre hBefore).1
  have hYB4 : backCarry Y (K + 1) 4 = 1 := (hPre hBefore).2
  have hCoefficients :
      (P 3 = 3 ∧ Q 3 = 6 ∧ Z 3 = 6) ∨
      (P 3 = 7 ∧ Q 3 = 15 ∧ Z 3 = 6) := by
    have hc := hFourteen hY3
    change Y14CoefficientRows (P 3) (Q 3) (Z 3) (Q 2) at hc
    rcases hc with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl ⟨h0.1, h0.2.1, h0.2.2.1⟩
    · exact Or.inr ⟨h1.1, h1.2.1, h1.2.2.1⟩
    · have hprev := h2.2.2.2
      omega
    · have hprev := h3.2.2.2
      omega
    · have hprev := h4.2.2.2
      omega
    · have hprev := h5.2.2.2
      omega
  have hZ3 : Z 3 = 6 := by rcases hCoefficients with h0 | h1 <;> omega
  rcases hFamily.1 with ⟨_hPpos, _hP8, _hY12, _hY14, _hPB3,
    hYL3, hYB3, hYL4, hPQ3⟩
  change carry Y 3 = 0 at hYL3
  change backCarry Y (K + 1) 3 = 1 at hYB3
  change carry Y 4 = 1 at hYL4
  change Q 3 = 2 * P 3 + backCarry P K 4 at hPQ3
  have hQZPorts :
      carry Q 3 = 0 ∧ carry Z 3 = 1 ∧ backCarry Z (K + 1) 3 = 0 := by
    rcases hFamily.2 with h0 | h1 | h2 | h3 | h4 | h5
    · rcases h0 with ⟨_hPrev, hQL, _hQB, hZL, hZB,
        _htQL, _htZL, _hQZ, _hz0, _hz1, _hYZ⟩
      exact ⟨hQL, hZL, hZB⟩
    · rcases h1 with ⟨_hPrev, hQL, _hQB, hZL, hZB,
        _htQL, _htZL, _hQZ, _hz0, _hz1, _hYZ⟩
      exact ⟨hQL, hZL, hZB⟩
    · have hprev : Q 2 = 4 := h2.1
      omega
    · have hprev : Q 2 = 4 := h3.1
      omega
    · have hprev : Q 2 = 18 := h4.1
      omega
    · have hprev : Q 2 = 18 := h5.1
      omega
  rcases r3_physical_step Z (K + 1) 3 hRows.z_admissible (by omega) with
    ⟨_hZL3b, _hZL4b, _hZB3b, hZB4b, hZLow, _hZBack⟩
  change carry Z 4 = (Z 3 + carry Z 3) / 10 at hZLow
  have hZL4 : carry Z 4 = 0 := by omega
  rcases hColumn with ⟨_hP9, _hPL3, _hPL4, _hPQ, _hQZ, hZY, hYA⟩
  change Y 3 + 10 * (carry Z 4 + backCarry Z (K + 1) 3) =
    2 * Z 3 + carry Z 3 + backCarry Z (K + 1) 4 at hZY
  change A 3 + 10 * (carry Y 4 + backCarry Y (K + 1) 3) =
    2 * Y 3 + carry Y 3 + backCarry Y (K + 1) 4 at hYA
  have hZB4 : backCarry Z (K + 1) 4 = 1 := by omega
  have hA3 : A 3 = 9 := by omega
  have hSI4 : backCarry S K 4 ≤ 1 := hSource.2.2.2.1
  have hSL3 : carry S 3 = 1 := hPorts.low3
  change P 3 = 2 * S 3 + carry S 3 + backCarry S K 4 at hSP3
  rcases r3_physical_step Q K 3 hRows.w_admissible (by omega) with
    ⟨_hQL3b, _hQL4b, _hQB3b, hQB4b, hQL, hQB⟩
  change carry Q 4 = (Q 3 + carry Q 3) / 10 at hQL
  change backCarry Q K 3 = (Q 3 + backCarry Q K 4) / 10 at hQB
  refine ⟨hK, hZ3, hY3, hA3, hSL4, ?_, hZL4, hZB4, hYL4, hYB4, ?_⟩
  · rcases hCoefficients with h0 | h1
    · have hp := h0.1
      omega
    · have hp := h1.1
      omega
  · rcases hCoefficients with h0 | h1
    · rcases h0 with ⟨hp, hq, _hz⟩
      exact Or.inl ⟨by omega, hp, hq, by omega, by omega, by omega⟩
    · rcases h1 with ⟨hp, hq, _hz⟩
      exact Or.inr ⟨by omega, hp, hq, by omega, by omega, by omega⟩

/-- The r=3 low-source exit can only be the departure or its immediate
predecessor. In particular both r+2=j and r+2<j are excluded using
the actual columns3/4, including their true reflected carries. -/
theorem small_z_low_three_near_departure
    (S P Q Z Y A v : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m j 3)
    (hPorts : SixNineZeroPorts S v K)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9) :
    j = 3 ∨ j = 4 := by
  have hj3 : 3 ≤ j := hRef.1.1
  by_cases hSmall : j ≤ 4
  · omega
  · have hj5 : 5 ≤ j := by omega
    rcases r3_before_ports S P Q Z Y A v K m j
      hRows hFirst hRef hPorts (by omega) with
      ⟨hK, _hZ3, _hY3, _hA3, _hSL4, _hSB4,
        hZL4, hZB4, hYL4, hYB4, hCases⟩
    have hA4 : A 4 = 9 := hBand 4 (by decide) (by omega)
    rcases r3_physical_step Y (K + 1) 4 hRows.y_admissible (by omega) with
      ⟨_hYL4b, hYL5b, _hYB4b, hYB5b, hYL, hYB⟩
    change carry Y 5 = (Y 4 + carry Y 4) / 10 at hYL
    change backCarry Y (K + 1) 4 =
      (Y 4 + backCarry Y (K + 1) 5) / 10 at hYB
    have hYA := r3_nongrowing_balance Y A (K + 1) 4
      hRows.y_admissible hRows.y_nongrowth hRows.ya_columns (by omega)
    change A 4 + 10 * (carry Y 5 + backCarry Y (K + 1) 4) =
      2 * Y 4 + carry Y 4 + backCarry Y (K + 1) 5 at hYA
    have hY4 : Y 4 = 14 := by omega
    rcases r3_physical_step Z (K + 1) 4 hRows.z_admissible (by omega) with
      ⟨_hZL4b, hZL5b, _hZB4b, hZB5b, hZL, hZB⟩
    change carry Z 5 = (Z 4 + carry Z 4) / 10 at hZL
    change backCarry Z (K + 1) 4 =
      (Z 4 + backCarry Z (K + 1) 5) / 10 at hZB
    have hZY := r3_nongrowing_balance Z Y (K + 1) 4
      hRows.z_admissible hRows.z_nongrowth hRows.zy_columns (by omega)
    change Y 4 + 10 * (carry Z 5 + backCarry Z (K + 1) 4) =
      2 * Z 4 + carry Z 4 + backCarry Z (K + 1) 5 at hZY
    have hZ4 : Z 4 = 17 := by omega
    have hQ4 : Q 4 ≤ 18 := hRows.w_admissible.2.2.1 4 (by omega)
    rcases r3_physical_step Q K 4 hRows.w_admissible (by omega) with
      ⟨hQL4b, hQL5b, hQB4b, _hQB5b, hQL, _hQB⟩
    change carry Q 5 = (Q 4 + carry Q 4) / 10 at hQL
    have hQZ := r3_growing_balance Q Z K 4
      hRows.w_admissible hRows.w_growth hRows.wz_columns (by decide) (by omega)
    change Z 4 + 10 * (carry Q 5 + backCarry Q K 3) =
      Q 4 + Q 3 + carry Q 4 + backCarry Q K 4 at hQZ
    rcases hCases with h0 | h1
    · rcases h0 with ⟨_hS3, _hP3, hQ3, _hPB4, hQL4, hQB3⟩
      omega
    · rcases h1 with ⟨_hS3, _hP3, hQ3, _hPB4, hQL4, hQB3⟩
      omega

#print axioms small_z_low_three_near_departure

private theorem r3_zero_zero_source
    (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hLow : carry S i = 0) (hBack : backCarry S K i = 0) :
    S i ≤ 4 ∧ carry S (i + 1) = 0 ∧
      P i = 2 * S i + backCarry S K (i + 1) ∧
      backCarry S K (i + 1) ≤ 1 := by
  rcases h with ⟨_hL, _hN, _hB, hI, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · rcases hSmall with ⟨hs, hn, _hb, he⟩
    exact ⟨hs, hn, by omega, hI⟩
  · rcases hNine with ⟨_hs, h01 | h10 | h11⟩
    · have hb := h01.2.2.2.1
      omega
    · have hl := h10.1
      omega
    · have hl := h11.1
      omega
  · have hb := hHigh.2.2.2.1
    omega

/-- The SAME r=3,j=4 boundary, including the actual column4 image
and the cut entering column5. The Q18 branch retains its reflected
Q bit; the Y12 branch retains its reflected Y bit. -/
def SmallZLowThreeFourRows
    (S P Q Z Y A : Nat → Nat) (K m : Nat) : Prop :=
  S 3 = 1 ∧ P 3 = 3 ∧ Q 3 = 6 ∧ Z 3 = 6 ∧ Y 3 = 14 ∧ A 3 = 9 ∧
  carry S 4 = 0 ∧ backCarry S K 4 = 0 ∧ carry S 5 = 0 ∧
  backCarry P K 4 = 0 ∧ carry P 5 = 0 ∧ carry Q 4 = 0 ∧
  carry Z 4 = 0 ∧ backCarry Z (K + 1) 4 = 1 ∧ carry Z 5 = 1 ∧
  carry Y 4 = 1 ∧ backCarry Y (K + 1) 4 = 1 ∧ carry Y 5 = 1 ∧
  ((S 4 = 2 ∧ P 4 = 4 ∧ Q 4 = 9 ∧ Z 4 = 15 ∧ Y 4 = 11 ∧ A 4 = 4 ∧
      backCarry S K 5 = 0 ∧ backCarry P K 5 = 1 ∧
      carry Q 5 = 0 ∧ backCarry Q K 5 = 0 ∧
      backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 1) ∨
    (S 4 = 4 ∧ P 4 = 9 ∧ Q 4 = 18 ∧ Z 4 = 15 ∧ Y 4 = 11 ∧ A 4 = 4 ∧
      backCarry S K 5 = 1 ∧ backCarry P K 5 = 0 ∧
      carry Q 5 = 1 ∧ backCarry Q K 5 ≤ 1 ∧
      backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 1 ∧ 6 ≤ m) ∨
    (S 4 = 2 ∧ P 4 = 4 ∧ Q 4 = 9 ∧ Z 4 = 16 ∧ Y 4 = 12 ∧
      A 4 = 5 + backCarry Y (K + 1) 5 ∧
      backCarry S K 5 = 0 ∧ backCarry P K 5 = 1 ∧
      carry Q 5 = 0 ∧ backCarry Q K 5 = 1 ∧
      backCarry Z (K + 1) 5 = 0 ∧ backCarry Y (K + 1) 5 ≤ 1))

/-- The departure bounds and 4<m are the unchanged retained departure
bounds and bad-order branch. No room, reset or carry selector is added.
The excluded Q3=15 orientation cannot reach this actual j=4 departure. -/
theorem small_z_low_three_last_predecessor
    (S P Q Z Y A v : Nat → Nat) (K m : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m 4 3)
    (hPorts : SixNineZeroPorts S v K)
    (hBad : 4 < m) (hALower : 4 ≤ A 4) (hAUpper : A 4 ≤ 8) :
    SmallZLowThreeFourRows S P Q Z Y A K m := by
  rcases r3_before_ports S P Q Z Y A v K m 4
    hRows hFirst hRef hPorts (by decide) with
    ⟨hK, hZ3, hY3, hA3, hSL4, hSB4, hZL4, hZB4, hYL4, hYB4, hCases⟩
  have hColumn := Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.pre_high_column
    P Q Z Y A K m 4 hRows hFirst (by decide) hBad
  rcases hColumn with ⟨hP4, _hPL4, hPL5, hPQ4, hQZ4, hZY4, hYA4⟩
  change Q 4 + 10 * backCarry P K 4 =
    2 * P 4 + backCarry P K 5 at hPQ4
  change Z 4 + 10 * (carry Q 5 + backCarry Q K 3) =
    Q 4 + Q 3 + carry Q 4 + backCarry Q K 4 at hQZ4
  change Y 4 + 10 * (carry Z 5 + backCarry Z (K + 1) 4) =
    2 * Z 4 + carry Z 4 + backCarry Z (K + 1) 5 at hZY4
  change A 4 + 10 * (carry Y 5 + backCarry Y (K + 1) 4) =
    2 * Y 4 + carry Y 4 + backCarry Y (K + 1) 5 at hYA4
  have hPB5b : backCarry P K 5 ≤ 1 :=
    carry_bounded P K hRows.p_admissible.2.2.1 (K - 5) (by omega)
  have hQ4b : Q 4 ≤ 18 := hRows.w_admissible.2.2.1 4 (by omega)
  rcases r3_physical_step Q K 4 hRows.w_admissible (by omega) with
    ⟨_hQL4b, hQL5b, hQB4b, hQB5b, hQL, hQB⟩
  change carry Q 5 = (Q 4 + carry Q 4) / 10 at hQL
  change backCarry Q K 4 = (Q 4 + backCarry Q K 5) / 10 at hQB
  rcases r3_physical_step Z (K + 1) 4 hRows.z_admissible (by omega) with
    ⟨_hZL4b, hZL5b, _hZB4b, hZB5b, hZL, hZB⟩
  change carry Z 5 = (Z 4 + carry Z 4) / 10 at hZL
  change backCarry Z (K + 1) 4 =
    (Z 4 + backCarry Z (K + 1) 5) / 10 at hZB
  rcases r3_physical_step Y (K + 1) 4 hRows.y_admissible (by omega) with
    ⟨_hYL4b, hYL5b, _hYB4b, hYB5b, hYL, hYB⟩
  change carry Y 5 = (Y 4 + carry Y 4) / 10 at hYL
  change backCarry Y (K + 1) 4 =
    (Y 4 + backCarry Y (K + 1) 5) / 10 at hYB
  have hY11 : 11 ≤ Y 4 := by omega
  have hY13 : Y 4 ≤ 13 := by omega
  have hYL5 : carry Y 5 = 1 := by omega
  have hZ15 : 15 ≤ Z 4 := by omega
  have hZ16 : Z 4 ≤ 16 := by omega
  have hZL5 : carry Z 5 = 1 := by omega
  have hOrientation :
      S 3 = 1 ∧ P 3 = 3 ∧ Q 3 = 6 ∧
        backCarry P K 4 = 0 ∧ carry Q 4 = 0 ∧ backCarry Q K 3 = 0 := by
    rcases hCases with h0 | h1
    · exact h0
    · rcases h1 with ⟨_hS3, _hP3, hQ3, hPB4, hQL4, hQB3⟩
      have hQ9 : Q 4 ≤ 9 := by omega
      by_cases hLow : carry Q 5 = 0
      · omega
      · have hOne : carry Q 5 = 1 := by omega
        omega
  rcases hOrientation with ⟨hS3, hP3, hQ3, hPB4, hQL4, hQB3⟩
  have hQCases :
      (Q 4 = 9 ∧ carry Q 5 = 0 ∧ backCarry Q K 4 = 0 ∧
        backCarry Q K 5 = 0 ∧ Z 4 = 15) ∨
      (Q 4 = 18 ∧ carry Q 5 = 1 ∧ backCarry Q K 4 = 1 ∧ Z 4 = 15) ∨
      (Q 4 = 9 ∧ carry Q 5 = 0 ∧ backCarry Q K 4 = 1 ∧
        backCarry Q K 5 = 1 ∧ Z 4 = 16) := by
    by_cases hZeq : Z 4 = 15
    · by_cases hNext : carry Q 5 = 0
      · exact Or.inl ⟨by omega, hNext, by omega, by omega, hZeq⟩
      · have hOne : carry Q 5 = 1 := by omega
        exact Or.inr (Or.inl ⟨by omega, hOne, by omega, hZeq⟩)
    · have hZeq16 : Z 4 = 16 := by omega
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, hZeq16⟩)
  have hS4 := nongrowing_low_image_ports S P K 4 hS hNG
    (by omega) (hSP 4 (by omega)) hP4
  obtain ⟨_hS4Small, hSL5, hSP4, hSB5b⟩ :=
    r3_zero_zero_source S P K 4 hS4 hSL4 hSB4
  change P 4 = 2 * S 4 + backCarry S K 5 at hSP4
  unfold SmallZLowThreeFourRows
  refine ⟨hS3, hP3, hQ3, hZ3, hY3, hA3, hSL4, hSB4, hSL5,
    hPB4, hPL5, hQL4, hZL4, hZB4, hZL5, hYL4, hYB4, hYL5, ?_⟩
  rcases hQCases with h0 | h1 | h2
  · rcases h0 with ⟨hQ4, hQL5, _hQB4, hQB5, hZ4⟩
    have hP4eq : P 4 = 4 := by omega
    have hPB5 : backCarry P K 5 = 1 := by omega
    have hY4 : Y 4 = 11 := by omega
    have hZB5 : backCarry Z (K + 1) 5 = 1 := by omega
    have hYB5 : backCarry Y (K + 1) 5 = 1 := by omega
    have hA4 : A 4 = 4 := by omega
    exact Or.inl ⟨by omega, hP4eq, hQ4, hZ4, hY4, hA4,
      by omega, hPB5, hQL5, hQB5, hZB5, hYB5⟩
  · rcases h1 with ⟨hQ4, hQL5, _hQB4, hZ4⟩
    have hP4eq : P 4 = 9 := by omega
    have hPB5 : backCarry P K 5 = 0 := by omega
    have hY4 : Y 4 = 11 := by omega
    have hZB5 : backCarry Z (K + 1) 5 = 1 := by omega
    have hYB5 : backCarry Y (K + 1) 5 = 1 := by omega
    have hA4 : A 4 = 4 := by omega
    have hm6 : 6 ≤ m := by
      by_cases hSix : 6 ≤ m
      · exact hSix
      · have hm5 : m = 5 := by omega
        have hB5 : backCarry P K 5 = 1 := by
          simpa only [backCarry, hm5] using hFirst.reflected
        omega
    exact Or.inr (Or.inl ⟨by omega, hP4eq, hQ4, hZ4, hY4, hA4,
      by omega, hPB5, hQL5, hQB5b, hZB5, hYB5, hm6⟩)
  · rcases h2 with ⟨hQ4, hQL5, _hQB4, hQB5, hZ4⟩
    have hP4eq : P 4 = 4 := by omega
    have hPB5 : backCarry P K 5 = 1 := by omega
    have hZB5 : backCarry Z (K + 1) 5 = 0 := by
      by_cases hZero : backCarry Z (K + 1) 5 = 0
      · exact hZero
      · have hOne : backCarry Z (K + 1) 5 = 1 := by omega
        exact False.elim
          (Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
            Q Z K 5 hRows.w_admissible hRows.z_admissible
            hRows.w_growth hRows.wz_columns (by decide) (by omega)
            ⟨by simpa only [Nat.reduceSub] using hQ4, hQL5, hQB5, hZL5, hOne⟩)
    have hY4 : Y 4 = 12 := by omega
    have hA4 : A 4 = 5 + backCarry Y (K + 1) 5 := by omega
    exact Or.inr (Or.inr ⟨by omega, hP4eq, hQ4, hZ4, hY4, hA4,
      by omega, hPB5, hQL5, hQB5, hZB5, hYB5b⟩)

#print axioms SmallZLowThreeFourRows
#print axioms small_z_low_three_last_predecessor

/-- The actual fifth column is split at the SAME first-high position.
The m=5 centre is retained. Below m, the Q9 branches have a fixed
P/Q image but retain the two genuine reflected high-row bits. -/
theorem small_z_low_three_fifth_column
    (S P Q Z Y A : Nat → Nat) (K m : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m) :
    5 ≤ m ∧
    (m = 5 →
      10 ≤ P 5 ∧ carry P 6 = 1 ∧ backCarry P K 5 = 1 ∧
      Q 5 = 2 * (P 5 - 10) + backCarry P K 6 ∧
      (K = 11 → P 5 % 2 = 0 ∧ backCarry P K 6 = 0)) ∧
    (5 < m →
      (Q 4 = 9 →
        S 5 = 4 ∧ P 5 = 9 ∧ Q 5 = 9 ∧
        carry S 6 = 0 ∧ backCarry S K 6 = 1 ∧
        carry P 6 = 0 ∧ backCarry P K 6 = 1 ∧
        carry Q 6 = 0 ∧ carry Z 6 = 1 ∧ carry Y 6 = 1 ∧
        ((Z 4 = 15 ∧ Z 5 = 18 ∧
            Y 5 = 17 + backCarry Z (K + 1) 6 ∧
            A 5 = 15 + 2 * backCarry Z (K + 1) 6 +
              backCarry Y (K + 1) 6 ∧
            backCarry Q K 6 = 0 ∧
            backCarry Z (K + 1) 6 ≤ 1 ∧ backCarry Y (K + 1) 6 ≤ 1) ∨
          (Z 4 = 16 ∧ Z 5 = 9 ∧ Y 5 = 9 ∧
            backCarry Q K 6 = 1 ∧ backCarry Z (K + 1) 6 = 0 ∧
            backCarry Y (K + 1) 6 = backCarry Y (K + 1) 5 ∧
            ((A 4 = 5 ∧ A 5 = 9) ∨ (A 4 = 6 ∧ A 5 = 0))))) ∧
      (Q 4 = 18 →
        LowImagePorts S P K 5 ∧ carry S 5 = 0 ∧ backCarry S K 5 = 1 ∧
        (S 5 = 9 ∨ (10 ≤ S 5 ∧ S 5 ≤ 14)))) := by
  rcases hFrame with ⟨_hS3, hP3, _hQ3, _hZ3, _hY3, _hA3,
    _hSL4, _hSB4, hSL5, _hPB4, _hPL5, _hQL4,
    _hZL4, _hZB4, hZL5, _hYL4, _hYB4, hYL5, hCases⟩
  have hP4small : P 4 ≤ 9 := by
    rcases hCases with h0 | h1 | h2
    · have hp := h0.2.1
      omega
    · have hp := h1.2.1
      omega
    · have hp := h2.2.1
      omega
  have hm5 : 5 ≤ m := by
    by_cases hFive : 5 ≤ m
    · exact hFive
    · have hmCases : m = 3 ∨ m = 4 := by
        have hStart := hFirst.start
        omega
      rcases hmCases with hm3 | hm4
      · have hh := hFirst.large
        rw [hm3] at hh
        omega
      · have hh := hFirst.large
        rw [hm4] at hh
        omega
  have hK : 11 ≤ K := by have hh := hFirst.half; omega
  refine ⟨hm5, ?_, ?_⟩
  · intro heq
    have hLarge : 10 ≤ P 5 := by simpa only [heq] using hFirst.large
    have hNext : carry P 6 = 1 := by
      simpa only [heq, Nat.reduceAdd] using hFirst.next_low
    have hBack : backCarry P K 5 = 1 := by
      simpa only [backCarry, heq] using hFirst.reflected
    have hPair := hFirst.pair
    rw [hRows.pw_columns m hFirst.valid] at hPair
    have ix : K - 1 - 5 = K - 6 := by omega
    have hQ5 : Q 5 = 2 * (P 5 - 10) + backCarry P K 6 := by
      simpa only [heq, backCarry, ix] using hPair
    refine ⟨hLarge, hNext, hBack, hQ5, ?_⟩
    intro hCentreWidth
    have hc := hFirst.centre (by omega)
    refine ⟨?_, ?_⟩
    · simpa only [heq] using hc.1
    · simpa only [backCarry, heq, hCentreWidth, Nat.reduceSub] using hc.2.1
  · intro hBefore
    have hColumn := Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.pre_high_column
      P Q Z Y A K m 5 hRows hFirst (by decide) hBefore
    rcases hColumn with ⟨hP5small, _hP5low, hPL6, hPQ5, hQZ5, hZY5, hYA5⟩
    change Q 5 + 10 * backCarry P K 5 =
      2 * P 5 + backCarry P K 6 at hPQ5
    change Z 5 + 10 * (carry Q 6 + backCarry Q K 4) =
      Q 5 + Q 4 + carry Q 5 + backCarry Q K 5 at hQZ5
    change Y 5 + 10 * (carry Z 6 + backCarry Z (K + 1) 5) =
      2 * Z 5 + carry Z 5 + backCarry Z (K + 1) 6 at hZY5
    change A 5 + 10 * (carry Y 6 + backCarry Y (K + 1) 5) =
      2 * Y 5 + carry Y 5 + backCarry Y (K + 1) 6 at hYA5
    have hSource5 := nongrowing_low_image_ports S P K 5 hS hNG
      (by omega) (hSP 5 (by omega)) hP5small
    constructor
    · intro hNine
      have hSmallPorts :
          backCarry S K 5 = 0 ∧ backCarry P K 5 = 1 ∧ carry Q 5 = 0 ∧
          backCarry Z (K + 1) 5 + backCarry Q K 5 = 1 := by
        rcases hCases with h0 | h1 | h2
        · rcases h0 with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, _hA4,
            hSB5, hPB5, hQL5, hQB5, hZB5, _hYB5⟩
          exact ⟨hSB5, hPB5, hQL5, by omega⟩
        · have hEighteen := h1.2.2.1
          omega
        · rcases h2 with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, _hA4,
            hSB5, hPB5, hQL5, hQB5, hZB5, _hYB5b⟩
          exact ⟨hSB5, hPB5, hQL5, by omega⟩
      rcases hSmallPorts with ⟨hSB5, hPB5, hQL5, hZQBack⟩
      rcases r3_physical_step P K 5 hRows.p_admissible (by omega) with
        ⟨_hPL5b, _hPL6b, _hPB5b, hPB6b, _hPL, hPB⟩
      change backCarry P K 5 = (P 5 + backCarry P K 6) / 10 at hPB
      have hP5 : P 5 = 9 := by omega
      have hPB6 : backCarry P K 6 = 1 := by omega
      have hQ5 : Q 5 = 9 := by omega
      obtain ⟨_hS5small, hSL6, hSP5, hSB6b⟩ :=
        r3_zero_zero_source S P K 5 hSource5 hSL5 hSB5
      change P 5 = 2 * S 5 + backCarry S K 6 at hSP5
      have hS5 : S 5 = 4 := by omega
      have hSB6 : backCarry S K 6 = 1 := by omega
      rcases r3_physical_step Q K 4 hRows.w_admissible (by omega) with
        ⟨_hQL4b, _hQL5b, _hQB4b, _hQB5b0, _hQL4eq, hQB4eq⟩
      change backCarry Q K 4 = (Q 4 + backCarry Q K 5) / 10 at hQB4eq
      rcases r3_physical_step Q K 5 hRows.w_admissible (by omega) with
        ⟨_hQL5b0, _hQL6b, hQB5b, hQB6b, hQL, hQB⟩
      change carry Q 6 = (Q 5 + carry Q 5) / 10 at hQL
      change backCarry Q K 5 = (Q 5 + backCarry Q K 6) / 10 at hQB
      have hQL6 : carry Q 6 = 0 := by omega
      have hQB4 : backCarry Q K 4 = backCarry Q K 5 := by omega
      have hQB6 : backCarry Q K 6 = backCarry Q K 5 := by omega
      rcases r3_physical_step Z (K + 1) 5 hRows.z_admissible (by omega) with
        ⟨_hZL5b, hZL6b, _hZB5b, hZB6b, hZL, hZB⟩
      change carry Z 6 = (Z 5 + carry Z 5) / 10 at hZL
      change backCarry Z (K + 1) 5 =
        (Z 5 + backCarry Z (K + 1) 6) / 10 at hZB
      rcases r3_physical_step Y (K + 1) 5 hRows.y_admissible (by omega) with
        ⟨_hYL5b, hYL6b, _hYB5b, hYB6b, hYL, hYB⟩
      change carry Y 6 = (Y 5 + carry Y 5) / 10 at hYL
      change backCarry Y (K + 1) 5 =
        (Y 5 + backCarry Y (K + 1) 6) / 10 at hYB
      have hZ9 : 9 ≤ Z 5 := by omega
      have hZL6 : carry Z 6 = 1 := by omega
      have hY9 : 9 ≤ Y 5 := by omega
      have hYL6 : carry Y 6 = 1 := by omega
      refine ⟨hS5, hP5, hQ5, hSL6, hSB6, hPL6, hPB6,
        hQL6, hZL6, hYL6, ?_⟩
      rcases hCases with h0 | h1 | h2
      · rcases h0 with ⟨_hS4, _hP4, _hQ4, hZ4, _hY4, _hA4,
          _hSB5, _hPB5, _hQL5, hQB5, hZB5, hYB5⟩
        have hZ5 : Z 5 = 18 := by omega
        have hY5 : Y 5 = 17 + backCarry Z (K + 1) 6 := by omega
        have hA5 : A 5 = 15 + 2 * backCarry Z (K + 1) 6 +
            backCarry Y (K + 1) 6 := by omega
        exact Or.inl ⟨hZ4, hZ5, hY5, hA5, by omega, hZB6b, hYB6b⟩
      · have hEighteen := h1.2.2.1
        omega
      · rcases h2 with ⟨_hS4, _hP4, _hQ4, hZ4, _hY4, hA4,
          _hSB5, _hPB5, _hQL5, hQB5, hZB5, hYB5b⟩
        have hZ5 : Z 5 = 9 := by omega
        have hZB6 : backCarry Z (K + 1) 6 = 0 := by omega
        have hY5 : Y 5 = 9 := by omega
        have hYB6 : backCarry Y (K + 1) 6 = backCarry Y (K + 1) 5 := by omega
        have hA5 : (A 4 = 5 ∧ A 5 = 9) ∨ (A 4 = 6 ∧ A 5 = 0) := by
          by_cases hZero : backCarry Y (K + 1) 5 = 0
          · exact Or.inl ⟨by omega, by omega⟩
          · have hOne : backCarry Y (K + 1) 5 = 1 := by omega
            exact Or.inr ⟨by omega, by omega⟩
        exact Or.inr ⟨hZ4, hZ5, hY5, by omega, hZB6, hYB6, hA5⟩
    · intro hEighteen
      have hSB5 : backCarry S K 5 = 1 := by
        rcases hCases with h0 | h1 | h2
        · have hNine := h0.2.2.1
          omega
        · rcases h1 with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, _hA4,
            hSB5, _hPB5, _hQL5, _hQB5b, _hZB5, _hYB5, _hm6⟩
          exact hSB5
        · have hNine := h2.2.2.1
          omega
      have hRange : S 5 = 9 ∨ (10 ≤ S 5 ∧ S 5 ≤ 14) := by
        rcases hSource5 with ⟨_hL, _hN, _hB, _hI, hSourceCases⟩
        rcases hSourceCases with hSmall | hNine | hHigh
        · have hb := hSmall.2.2.1
          omega
        · exact Or.inl hNine.1
        · exact Or.inr ⟨hHigh.1, hHigh.2.1⟩
      exact ⟨hSource5, hSL5, hSB5, hRange⟩

#print axioms small_z_low_three_fifth_column


private theorem r3_one_following_not_nine
    (A B G E : Nat → Nat) (V U : Nat)
    (h : Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4) :
    A 5 ≠ 9 := by
  intro hNine
  rcases h.cases with hFive | hNineSource
  · rcases hFive with ⟨_hB, _hBB, _hG, _hGB, _hBL, _hGL, _hE, hA, _hAL, _hAB⟩
    change A 5 = 0 at hA
    omega
  · rcases hNineSource with ⟨_hB, _hBB, _hG, _hBL, _hGL, _hE, _hGB, hAllocation⟩
    rcases hAllocation with hLow | hHigh
    · have hA : A 5 = 4 := hLow.1
      omega
    · have hA : A 5 = 13 := hHigh.1
      omega

private theorem r3_two_following_nine_source
    (A B G E : Nat → Nat) (V U : Nat)
    (h : Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4)
    (hNine : A 5 = 9) : B 5 = 15 := by
  rcases h.source_cases with hTen | hTwelve | hThirteen | hFifteen
  · rcases h.incoming_ten hTen with hLow | hHigh
    · have hA : A 5 = 5 := hLow.1
      omega
    · have hA : A 5 = 14 := hHigh.1
      omega
  · rcases h.incoming_twelve hTwelve with hLow | hHigh
    · have hA : A 5 = 7 := hLow.1
      omega
    · have hA : A 5 = 16 := hHigh.1
      omega
  · rcases h.incoming_thirteen hThirteen with hLow | hHigh
    · have hA : A 5 = 8 := hLow.1
      omega
    · have hA : A 5 = 17 := hHigh.1
      omega
  · exact hFifteen

private theorem r3_three_following_zero_source
    (A B G E : Nat → Nat) (V U : Nat)
    (h : Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing A B G E V U 4)
    (hZero : A 5 = 0) : B 5 = 6 := by
  rcases h.source_cases with hSix | hSeven | hEight | hNine
  · exact hSix
  · rcases h.incoming_seven hSeven with hLow | hHigh
    · have hA : A 5 = 1 := hLow.1
      omega
    · have hA : A 5 = 10 := hHigh.1
      omega
  · rcases h.incoming_eight hEight with hLow | hHigh
    · have hA : A 5 = 2 := hLow.1
      omega
    · have hA : A 5 = 11 := hHigh.1
      omega
  · rcases h.incoming_nine hNine with hLow | hHigh
    · have hA : A 5 = 3 := hLow.1
      omega
    · have hA : A 5 = 12 := hHigh.1
      omega

/-- Every downstream input is a literal retained departure field.
The conclusion is restricted to 5<m; the first-high m=5 boundary
remains in small_z_low_three_fifth_column. No post-departure band
or reflected selector is assumed. -/
theorem small_z_low_three_retained_departure_cases
    (S P Q Z Y A B G E : Nat → Nat) (K m V U : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m)
    (hB : Admissible U B)
    (hBalance : E 4 + 9 = 2 * A 4 + backCarry B U 5)
    (hZero : E 4 = 0 →
      Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext A B G E V U 4)
    (hOne : E 4 = 1 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4)
    (hTwo : E 4 = 2 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4)
    (hThree : E 4 = 3 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing A B G E V U 4)
    (hFour : E 4 = 4 →
      Direct196Nongrowth.KFourUnitFourCoupledExitCore.FourLowerNext A B G E V U 4) :
    5 < m →
      (Q 4 = 18 ∧ Z 4 = 15 ∧ A 4 = 4 ∧ E 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext A B G E V U 4) ∨
      (Q 4 = 9 ∧ Z 4 = 16 ∧ A 4 = 5 ∧ A 5 = 9 ∧ E 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4 ∧
        B 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap A V 4) ∨
      (Q 4 = 9 ∧ Z 4 = 16 ∧ A 4 = 6 ∧ A 5 = 0 ∧ E 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing A B G E V U 4 ∧
        B 5 = 6) := by
  have hFifth := small_z_low_three_fifth_column
    S P Q Z Y A K m hS hNG hSP hRows hFirst hFrame
  intro hBefore
  have hBBit : backCarry B U 5 ≤ 1 := by
    exact carry_bounded B U hB.2.2.1 (U - 5) (by omega)
  rcases hFrame with ⟨_hS3, _hP3, _hQ3, _hZ3, _hY3, _hA3,
    _hSL4, _hSB4, _hSL5, _hPB4, _hPL5, _hQL4,
    _hZL4, _hZB4, _hZL5, _hYL4, _hYB4, _hYL5, hCases⟩
  rcases hCases with hLowNine | hEighteen | hUpperNine
  · rcases hLowNine with ⟨_hS4, _hP4, hQ4, hZ4, _hY4, hA4,
      _hSB5, _hPB5, _hQL5, _hQB5, _hZB5, _hYB5⟩
    have hE4 : E 4 = 0 := by omega
    have hA5 : A 5 = 9 := (hZero hE4).incoming_next
    have hNext := (hFifth.2.2 hBefore).1 hQ4
    rcases hNext with ⟨_hS5, _hP5, _hQ5, _hSL6, _hSB6, _hPL6,
      _hPB6, _hQL6, _hZL6, _hYL6, hOut⟩
    rcases hOut with hHigh | hOther
    · have hAeq := hHigh.2.2.2.1
      omega
    · have hZeq := hOther.1
      omega
  · rcases hEighteen with ⟨_hS4, _hP4, hQ4, hZ4, _hY4, hA4,
      _hSB5, _hPB5, _hQL5, _hQB5, _hZB5, _hYB5, _hm6⟩
    have hE4 : E 4 = 0 := by omega
    exact Or.inl ⟨hQ4, hZ4, hA4, hE4, hZero hE4⟩
  · rcases hUpperNine with ⟨_hS4, _hP4, hQ4, hZ4, _hY4, _hA4,
      _hSB5, _hPB5, _hQL5, _hQB5, _hZB5, _hYB5b⟩
    have hNext := (hFifth.2.2 hBefore).1 hQ4
    rcases hNext with ⟨_hS5, _hP5, _hQ5, _hSL6, _hSB6, _hPL6,
      _hPB6, _hQL6, _hZL6, _hYL6, hOut⟩
    have hAOut : (A 4 = 5 ∧ A 5 = 9) ∨ (A 4 = 6 ∧ A 5 = 0) := by
      rcases hOut with hOther | hLow
      · have hZeq := hOther.1
        omega
      · exact hLow.2.2.2.2.2.2
    rcases hAOut with hFive | hSix
    · rcases hFive with ⟨hA4, hA5⟩
      have hE4 : E 4 = 2 := by
        by_cases hOneValue : E 4 = 1
        · exact False.elim (r3_one_following_not_nine A B G E V U
            (hOne hOneValue) hA5)
        · omega
      have hTwoNext := hTwo hE4
      have hB5 : B 5 = 15 :=
        r3_two_following_nine_source A B G E V U hTwoNext hA5
      exact Or.inr (Or.inl ⟨hQ4, hZ4, hA4, hA5, hE4, hTwoNext,
        hB5, hTwoNext.incoming_fifteen hB5⟩)
    · rcases hSix with ⟨hA4, hA5⟩
      have hE4 : E 4 = 3 := by
        by_cases hFourValue : E 4 = 4
        · rcases (hFour hFourValue).incoming_cases with hLow | hHigh
          · have hA : A 5 = 6 := hLow.1
            omega
          · have hA : A 5 = 15 := hHigh.1
            omega
        · omega
      have hThreeNext := hThree hE4
      have hB5 : B 5 = 6 :=
        r3_three_following_zero_source A B G E V U hThreeNext hA5
      exact Or.inr (Or.inr ⟨hQ4, hZ4, hA4, hA5, hE4, hThreeNext, hB5⟩)

#print axioms small_z_low_three_retained_departure_cases


private theorem r3_one_following_not_eleven
    (A B G E : Nat → Nat) (V U : Nat)
    (h : Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4) :
    A 5 ≠ 11 := by
  intro hEleven
  rcases h.cases with hFive | hNine
  · rcases hFive with ⟨_hB, _hBB, _hG, _hGB, _hBL, _hGL, _hE, hA, _hAL, _hAB⟩
    have hA0 : A 5 = 0 := hA
    omega
  · rcases hNine with ⟨_hB, _hBB, _hG, _hBL, _hGL, _hE, _hGB, hAllocation⟩
    rcases hAllocation with hLow | hHigh
    · have hA : A 5 = 4 := hLow.1
      omega
    · have hA : A 5 = 13 := hHigh.1
      omega

private theorem r3_two_following_not_eleven
    (A B G E : Nat → Nat) (V U : Nat)
    (h : Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4) :
    A 5 ≠ 11 := by
  intro hEleven
  rcases h.source_cases with hTen | hTwelve | hThirteen | hFifteen
  · rcases h.incoming_ten hTen with hLow | hHigh
    · have hA : A 5 = 5 := hLow.1
      omega
    · have hA : A 5 = 14 := hHigh.1
      omega
  · rcases h.incoming_twelve hTwelve with hLow | hHigh
    · have hA : A 5 = 7 := hLow.1
      omega
    · have hA : A 5 = 16 := hHigh.1
      omega
  · rcases h.incoming_thirteen hThirteen with hLow | hHigh
    · have hA : A 5 = 8 := hLow.1
      omega
    · have hA : A 5 = 17 := hHigh.1
      omega
  · have hA : A 5 = 9 := (h.incoming_fifteen hFifteen).1
    omega

/-- At the SAME m=5, K=11 is the true odd centre of S/P/Q.
Its actual evenness and the even-width Z/Y centre are derived.
No parity, room or post-departure band is supplied as a premise. -/
theorem small_z_low_three_first_high_not_centre
    (S P Q Z Y A B G E : Nat → Nat) (K m V U : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m)
    (hB : Admissible U B)
    (hBalance : E 4 + 9 = 2 * A 4 + backCarry B U 5)
    (hOne : E 4 = 1 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4)
    (hTwo : E 4 = 2 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4) :
    m = 5 → 12 ≤ K := by
  intro hm5
  have hKLower : 11 ≤ K := by have hh := hFirst.half; omega
  by_cases hRoom : 12 ≤ K
  · exact hRoom
  · have hK11 : K = 11 := by omega
    have hFifth := small_z_low_three_fifth_column
      S P Q Z Y A K m hS hNG hSP hRows hFirst hFrame
    rcases hFifth.2.1 hm5 with ⟨hPHigh, _hPL6, _hPB5, hPQ5, hCentre⟩
    have hPB6 : backCarry P K 6 = 0 := (hCentre hK11).2
    rcases hFrame with ⟨_hS3, _hP3, _hQ3, _hZ3, _hY3, _hA3,
      _hSL4, _hSB4, hSL5, _hPB4, _hPL5, _hQL4,
      _hZL4, _hZB4, hZL5, _hYL4, _hYB4, hYL5, hCases⟩
    have hCommon : Q 4 = 9 ∧ carry Q 5 = 0 ∧ backCarry S K 5 = 0 := by
      rcases hCases with h0 | h1 | h2
      · rcases h0 with ⟨_hS4, _hP4, hQ4, _hZ4, _hY4, _hA4,
          hSB5, _hPB5, hQL5, _hQB5, _hZB5, _hYB5⟩
        exact ⟨hQ4, hQL5, hSB5⟩
      · rcases h1 with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, _hA4,
          _hSB5, _hPB5, _hQL5, _hQB5, _hZB5, _hYB5, hm6⟩
        omega
      · rcases h2 with ⟨_hS4, _hP4, hQ4, _hZ4, _hY4, _hA4,
          hSB5, _hPB5, hQL5, _hQB5, _hZB5, _hYB5⟩
        exact ⟨hQ4, hQL5, hSB5⟩
    rcases hCommon with ⟨hQ4, hQL5, hSB5⟩
    have hSB6 : backCarry S K 6 = 0 := by
      simpa only [backCarry, hK11, Nat.reduceSub] using hSL5
    have hSEven : S 5 % 2 = 0 :=
      hS.2.2.2.2 5 (by omega) (by omega)
    rcases r3_physical_step S K 5 hS (by omega) with
      ⟨_hSL5b, _hSL6b, _hSB5b, _hSB6b, hSL, hSB⟩
    change carry S 6 = (S 5 + carry S 5) / 10 at hSL
    change backCarry S K 5 = (S 5 + backCarry S K 6) / 10 at hSB
    have hSL6 : carry S 6 = 0 := by omega
    have hSP5 := r3_nongrowing_balance S P K 5 hS hNG hSP (by omega)
    change P 5 + 10 * (carry S 6 + backCarry S K 5) =
      2 * S 5 + carry S 5 + backCarry S K 6 at hSP5
    have hSChoices : S 5 = 6 ∨ S 5 = 8 := by omega
    have hQChoices : Q 5 = 4 ∨ Q 5 = 12 := by
      rcases hSChoices with hSix | hEight
      · have hp : P 5 = 12 := by omega
        exact Or.inl (by omega)
      · have hp : P 5 = 16 := by omega
        exact Or.inr (by omega)
    have hQB6 : backCarry Q K 6 = 0 := by
      simpa only [backCarry, hK11, Nat.reduceSub] using hQL5
    have hZCentre : backCarry Z (K + 1) 6 = carry Z 6 := by
      simp only [backCarry, hK11, Nat.reduceAdd, Nat.reduceSub]
    have hYCentre : backCarry Y (K + 1) 6 = carry Y 6 := by
      simp only [backCarry, hK11, Nat.reduceAdd, Nat.reduceSub]
    rcases r3_physical_step Q K 4 hRows.w_admissible (by omega) with
      ⟨_hQL4b, _hQL5b, _hQB4b, _hQB5b, _hQL4eq, hQB4eq⟩
    change backCarry Q K 4 = (Q 4 + backCarry Q K 5) / 10 at hQB4eq
    rcases r3_physical_step Q K 5 hRows.w_admissible (by omega) with
      ⟨_hQL5b, _hQL6b, _hQB5b, _hQB6b, hQL, hQB⟩
    change carry Q 6 = (Q 5 + carry Q 5) / 10 at hQL
    change backCarry Q K 5 = (Q 5 + backCarry Q K 6) / 10 at hQB
    have hQZ5 := r3_growing_balance Q Z K 5
      hRows.w_admissible hRows.w_growth hRows.wz_columns (by decide) (by omega)
    change Z 5 + 10 * (carry Q 6 + backCarry Q K 4) =
      Q 5 + Q 4 + carry Q 5 + backCarry Q K 5 at hQZ5
    rcases r3_physical_step Z (K + 1) 5 hRows.z_admissible (by omega) with
      ⟨_hZL5b, _hZL6b, _hZB5b, _hZB6b, hZL, _hZB⟩
    change carry Z 6 = (Z 5 + carry Z 5) / 10 at hZL
    have hZY5 := r3_nongrowing_balance Z Y (K + 1) 5
      hRows.z_admissible hRows.z_nongrowth hRows.zy_columns (by omega)
    change Y 5 + 10 * (carry Z 6 + backCarry Z (K + 1) 5) =
      2 * Z 5 + carry Z 5 + backCarry Z (K + 1) 6 at hZY5
    rcases r3_physical_step Y (K + 1) 5 hRows.y_admissible (by omega) with
      ⟨_hYL5b, _hYL6b, _hYB5b, _hYB6b, hYL, hYB⟩
    change carry Y 6 = (Y 5 + carry Y 5) / 10 at hYL
    change backCarry Y (K + 1) 5 =
      (Y 5 + backCarry Y (K + 1) 6) / 10 at hYB
    have hYA5 := r3_nongrowing_balance Y A (K + 1) 5
      hRows.y_admissible hRows.y_nongrowth hRows.ya_columns (by omega)
    change A 5 + 10 * (carry Y 6 + backCarry Y (K + 1) 5) =
      2 * Y 5 + carry Y 5 + backCarry Y (K + 1) 6 at hYA5
    have hBBit : backCarry B U 5 ≤ 1 :=
      carry_bounded B U hB.2.2.1 (U - 5) (by omega)
    rcases hCases with hLowNine | hEighteen | hUpperNine
    · rcases hLowNine with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, _hA4,
        _hSB5, _hPB5, _hQL5, hQB5, hZB5, hYB5⟩
      have hQ5 : Q 5 = 4 := by
        rcases hQChoices with hFour | hTwelve <;> omega
      have hQL6 : carry Q 6 = 0 := by omega
      have hQB4 : backCarry Q K 4 = 0 := by omega
      have hZ5 : Z 5 = 13 := by omega
      have hZL6 : carry Z 6 = 1 := by omega
      have hZB6 : backCarry Z (K + 1) 6 = 1 := by omega
      have hY5 : Y 5 = 8 := by omega
      have hYL6 : carry Y 6 = 0 := by omega
      have hYB6 : backCarry Y (K + 1) 6 = 0 := by omega
      omega
    · rcases hEighteen with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, _hA4,
        _hSB5, _hPB5, _hQL5, _hQB5, _hZB5, _hYB5, hm6⟩
      omega
    · rcases hUpperNine with ⟨_hS4, _hP4, _hQ4, _hZ4, _hY4, hA4eq,
        _hSB5, _hPB5, _hQL5, hQB5, hZB5, _hYB5b⟩
      have hQ5 : Q 5 = 12 := by
        rcases hQChoices with hFour | hTwelve <;> omega
      have hQL6 : carry Q 6 = 1 := by omega
      have hQB4 : backCarry Q K 4 = 1 := by omega
      have hZ5 : Z 5 = 2 := by omega
      have hZL6 : carry Z 6 = 0 := by omega
      have hZB6 : backCarry Z (K + 1) 6 = 0 := by omega
      have hY5 : Y 5 = 5 := by omega
      have hYL6 : carry Y 6 = 0 := by omega
      have hYB6 : backCarry Y (K + 1) 6 = 0 := by omega
      have hYB5 : backCarry Y (K + 1) 5 = 0 := by omega
      have hA4 : A 4 = 5 := by omega
      have hA5 : A 5 = 11 := by omega
      have hECases : E 4 = 1 ∨ E 4 = 2 := by omega
      rcases hECases with hEOne | hETwo
      · exact False.elim
          (r3_one_following_not_eleven A B G E V U (hOne hEOne) hA5)
      · exact False.elim
          (r3_two_following_not_eleven A B G E V U (hTwo hETwo) hA5)

#print axioms small_z_low_three_first_high_not_centre

end Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore
