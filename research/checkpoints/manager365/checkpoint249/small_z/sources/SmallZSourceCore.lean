import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

/-!
Small-Z exits on the SAME classified source history.
A high current source after an even predecessor image forces an incoming
source carry one. The source-nine / zero-image matched11 case is retained.
The first source reignition is at least two columns earlier unless r=4.
SOURCE_ONLY_UNCOMPILED. No order, existence, or original196 resolution.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

set_option autoImplicit false
set_option Elab.async false

/-- Exact even-image predecessor alternatives with reflected inner one. -/
def SmallEvenPredecessorRows (s p low nextCarry back : Nat) : Prop :=
  (p = 0 ∧ s = 9 ∧ low = 1 ∧ nextCarry = 1 ∧ back = 1) ∨
  (p = 2 ∧ s = 0 ∧ low = 1 ∧ nextCarry = 0 ∧ back = 0) ∨
  (p = 2 ∧ s = 10 ∧ low = 1 ∧ nextCarry = 1 ∧ back = 1)

theorem low_image_small_even_inner_one
    (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hInner : backCarry S K (i + 1) = 1)
    (hSmall : P i = 0 ∨ P i = 2) :
    carry S i = 1 ∧
      SmallEvenPredecessorRows (S i) (P i) (carry S i)
        (carry S (i + 1)) (backCarry S K i) := by
  rcases h with ⟨hLow, hNext, hBack, hInnerBound, hCases⟩
  unfold SmallEvenPredecessorRows
  rcases hCases with hSmallCase | hNine | hHigh
  · rcases hSmallCase with ⟨hS, hn, hb, he⟩
    rcases hSmall with hp | hp <;> omega
  · rcases hNine with ⟨hS, h01 | h10 | h11⟩
    · rcases h01 with ⟨hl, hi, hn, hb, hp⟩
      rcases hSmall with hp0 | hp2 <;> omega
    · rcases h10 with ⟨hl, hi, hn, hb, hp⟩
      omega
    · rcases h11 with ⟨hl, hi, hn, hb, hp⟩
      exact ⟨hl, Or.inl ⟨hp, hS, hl, hn, hb⟩⟩
  · rcases hHigh with ⟨hS10, hS14, hn, hb, he⟩
    rcases hSmall with hp | hp <;> omega

theorem small_z_previous_image
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) : P (r - 1) = 0 ∨ P (r - 1) = 2 := by
  rcases hClass with ⟨_hrj, _hrm, _hExit, _hColumn, _hEdge, hFamily,
    _hSource, _hMatched, _hRange, hPrevious, _hBefore, _hAt,
    _hFourteen, _hFar, _hLarge⟩
  have hQ : Q (r - 1) = 0 ∨ Q (r - 1) = 4 := by
    rcases hFamily.2 with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl h0.1
    · exact Or.inl h1.1
    · exact Or.inr h2.1
    · exact Or.inr h3.1
    · rcases h4 with ⟨_, _, _, _, _, _, _, _, hz, _, _⟩
      omega
    · rcases h5 with ⟨_, _, _, _, _, _, _, _, hz, _, _⟩
      omega
  rcases hPrevious with ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hp⟩
  · exact Or.inl hp
  · exact Or.inr hp
  · omega

/-- The complete classified exit stays attached to its source constraints. -/
def SmallZHighSourceRefinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) : Prop :=
  ClassifiedExit S P Q Z Y A K m j r ∧ Z r ≤ 7 ∧ 10 ≤ S r ∧
  carry S (r - 1) = 1 ∧ backCarry S K r = 1 ∧
  SmallEvenPredecessorRows (S (r - 1)) (P (r - 1))
    (carry S (r - 1)) (carry S r) (backCarry S K (r - 1)) ∧
  ∃ q, FirstSourceReignition S P K r q ∧
    ((r = 4 ∧ q = 4) ∨ (6 ≤ r ∧ q + 2 ≤ r))

/-- All assumptions are retained source/reset/classification fields.
The existing first-reignition theorem is reused, not reproved. -/
theorem small_z_high_source_refinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0) (hThird : S 3 ≤ 4)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hHigh : 10 ≤ S r) :
    SmallZHighSourceRefinement S P Q Z Y A K m j r := by
  have hClass0 := hClass
  have hPrevious := small_z_previous_image S P Q Z Y A K m j r hClass hSmall
  rcases hClass with ⟨_hrj, hrm, hExit, _hColumn, _hEdge, _hFamily,
    hSource, _hMatched, _hRange, _hPreviousRows, _hBefore, _hAt,
    _hFourteen, _hFar, _hLarge⟩
  have hr3 := hExit.start
  have hr4 : 4 ≤ r := by
    by_cases heq : r = 3
    · rw [heq] at hHigh
      omega
    · omega
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have hPSmall : ∀ i, i ≤ r → P i ≤ 9 := by
    intro i hir
    exact hFirst.before i (by omega)
  have hBack : backCarry S K r = 1 := by
    rcases hSource with ⟨_hl, _hn, _hb, _hi, hCases⟩
    rcases hCases with hLow | hNine | hHighCase
    · have hs := hLow.1
      omega
    · have hs := hNine.1
      omega
    · exact hHighCase.2.2.2.1
  have hIndex : r - 1 + 1 = r := by omega
  have hPredPorts := nongrowing_low_image_ports S P K (r - 1) hS hNG
    (by omega) (hSP (r - 1) (by omega)) (hPSmall (r - 1) (by omega))
  have hPred := low_image_small_even_inner_one S P K (r - 1) hPredPorts
    (by simpa only [hIndex] using hBack) hPrevious
  rw [hIndex] at hPred
  obtain ⟨q, hRe⟩ := first_reignition_exists S P K r hS hNG hSP
    hrK hPSmall hReset ⟨r, hr4, by omega, hHigh⟩
  have hRe0 := hRe
  rcases hRe with ⟨hq4, hqr, _h10, _h14, _hBeforeS, hLow,
    _hNext, _hBackQ, _hInnerQ, _hImageQ⟩
  have hGap : (r = 4 ∧ q = 4) ∨ (6 ≤ r ∧ q + 2 ≤ r) := by
    by_cases heq : r = 4
    · exact Or.inl ⟨heq, by omega⟩
    · have hPred4 : 4 ≤ r - 1 := by omega
      have hStrict : q < r - 1 := by
        by_cases hlt : q < r - 1
        · exact hlt
        · have hz := hLow (r - 1) hPred4 (by omega)
          have hOne := hPred.1
          omega
      exact Or.inr ⟨by omega, by omega⟩
  exact ⟨hClass0, hSmall, hHigh, hPred.1, hBack, hPred.2, q, hRe0, hGap⟩

/-- The exceptional r=4 high-source Y14 boundary has exactly two rows. -/
theorem small_z_high_y14_at_four
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRef : SmallZHighSourceRefinement S P Q Z Y A K m j r)
    (hY14 : Y r = 14) (hr4 : r = 4) :
    S 3 = 0 ∧ P 3 = 2 ∧ Z 4 = 7 ∧
      ((S 4 = 10 ∧ P 4 = 1 ∧ Q 4 = 3 ∧ backCarry S K 5 = 1) ∨
        (S 4 = 13 ∧ P 4 = 6 ∧ Q 4 = 12 ∧ backCarry S K 5 = 0)) := by
  subst r
  rcases hRef with ⟨hClass, hSmall, _hHigh, _hPredCarry, _hBack,
    hPredRows, q, hRe, _hGap⟩
  rcases hRe with ⟨hq4, hqr, _h10, _h14, _hBeforeS, hLow,
    _hNext, _hBackQ, hInner, hImage⟩
  have hq : q = 4 := by omega
  subst q
  have hZero : carry S 4 = 0 := hLow 4 (by omega) (by omega)
  have hPrevious : S 3 = 0 ∧ P 3 = 2 := by
    simp only [Nat.reduceSub] at hPredRows
    rcases hPredRows with h0 | hLowRow | hHighRow
    · rcases h0 with ⟨_, _, _, hn, _⟩
      omega
    · exact ⟨hLowRow.2.1, hLowRow.1⟩
    · rcases hHighRow with ⟨_, _, _, hn, _⟩
      omega
  rcases hClass with ⟨_hrj, _hrm, _hExit, _hColumn, _hEdge, _hFamily,
    _hSource, _hMatched, _hRange, hPrior, _hBefore, _hAt,
    hFourteen, _hFar, _hLarge⟩
  have hQPrevious : Q 3 = 4 := by
    simp only [Nat.reduceSub] at hPrior
    rcases hPrior with ⟨hq, hp⟩ | ⟨hq, hp⟩ | ⟨hq, hp⟩ <;> omega
  have hRows := hFourteen hY14
  simp only [Nat.reduceSub] at hRows
  simp only [Nat.reduceAdd] at hInner hImage
  rcases hRows with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨_, _, _, hPrev⟩
    omega
  · rcases h1 with ⟨_, _, _, hPrev⟩
    omega
  · rcases h2 with ⟨hp, hq, hz, _⟩
    exact ⟨hPrevious.1, hPrevious.2, hz, Or.inl (by omega)⟩
  · rcases h3 with ⟨hp, hq, hz, _⟩
    exact ⟨hPrevious.1, hPrevious.2, hz, Or.inr (by omega)⟩
  · rcases h4 with ⟨_, _, _, hPrev⟩
    omega
  · rcases h5 with ⟨_, _, _, hPrev⟩
    omega

#print axioms SmallEvenPredecessorRows
#print axioms low_image_small_even_inner_one
#print axioms small_z_previous_image
#print axioms SmallZHighSourceRefinement
#print axioms small_z_high_source_refinement
#print axioms small_z_high_y14_at_four

end Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
