import P196.Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

/-!
First actual S-reignition after reset4 before the SAME earliest Y-high.
Necessary source-history restrictions only. No full symmetric word or
actual196 realization is asserted. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore

set_option autoImplicit false
set_option Elab.async false

theorem upper_family_Q_not_nine (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y) : q ≠ 9 := by
  rcases h.2 with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨_, _, _, _, _, _, _, hq, hz0, hz1, _⟩
    omega
  · rcases h1 with ⟨_, _, _, _, _, _, _, hq, hz0, hz1, _⟩
    omega
  · rcases h2 with ⟨_, _, _, _, _, _, _, hq, hz0, hz1, _⟩
    omega
  · rcases h3 with ⟨_, _, _, _, _, _, _, hq, hz0, hz1, _⟩
    omega
  · rcases h4 with ⟨_, _, _, _, _, _, _, hq, hz0, hz1, _⟩
    omega
  · rcases h5 with ⟨_, _, _, _, _, _, _, hq, hz0, hz1, _⟩
    omega

/-- Existing odd-lock excludes every odd Q before a non-nine exit. -/
theorem before_exit_even
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hrm : r < m) (hNotNine : Q r ≠ 9) :
    ∀ i, i < r → Q i % 2 = 0 := by
  intro i hir
  by_cases hEven : Q i % 2 = 0
  · exact hEven
  · have hb : Q i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hOdd : Q i % 2 = 1 := by omega
    have hNine := first_high_odd_locks_suffix P Q Z Y A K 3 m i r
      hRows hFirst (by omega) hOdd hir hrm
    exact False.elim (hNotNine hNine)

def FirstSourceReignition (S P : Nat → Nat) (K r q : Nat) : Prop :=
  4 ≤ q ∧ q ≤ r ∧ 10 ≤ S q ∧ S q ≤ 14 ∧
  (∀ i, 4 ≤ i → i < q → S i ≤ 9) ∧
  (∀ i, 4 ≤ i → i ≤ q → carry S i = 0) ∧
  carry S (q + 1) = 1 ∧ backCarry S K q = 1 ∧
  backCarry S K (q + 1) ≤ 1 ∧
  P q + 20 = 2 * S q + backCarry S K (q + 1)

private theorem bounded_high (S : Nat → Nat) (a : Nat) :
    ∀ n,
      (∀ i, a ≤ i → i ≤ a + n → S i ≤ 9) ∨
      (∃ q, a ≤ q ∧ q ≤ a + n ∧ 10 ≤ S q ∧
        ∀ i, a ≤ i → i < q → S i ≤ 9) := by
  intro n
  induction n with
  | zero =>
      by_cases h : S a ≤ 9
      · apply Or.inl
        intro i hai hia
        have hi : i = a := by omega
        rw [hi]
        exact h
      · apply Or.inr
        refine ⟨a, by omega, by omega, by omega, ?_⟩
        intro i hai hia
        omega
  | succ n ih =>
      rcases ih with hAll | hFirst
      · by_cases h : S (a + n + 1) ≤ 9
        · apply Or.inl
          intro i hai hi
          by_cases hin : i ≤ a + n
          · exact hAll i hai hin
          · have he : i = a + n + 1 := by omega
            rw [he]
            exact h
        · apply Or.inr
          refine ⟨a + n + 1, by omega, by omega, by omega, ?_⟩
          intro i hai hi
          exact hAll i hai (by omega)
      · obtain ⟨q, haq, hqn, hLarge, hBefore⟩ := hFirst
        exact Or.inr ⟨q, haq, by omega, hLarge, hBefore⟩

private theorem zero_forward_from_reset (S : Nat → Nat) (a n : Nat)
    (hReset : carry S a = 0) (hSmall : ∀ i, a ≤ i → i < a + n → S i ≤ 9) :
    carry S (a + n) = 0 := by
  revert hSmall
  induction n with
  | zero =>
      intro _hSmall
      simpa only [Nat.add_zero] using hReset
  | succ n ih =>
      intro hSmall
      have hLow := ih (by intro i hai hin; apply hSmall i hai; omega)
      have hS := hSmall (a + n) (by omega) (by omega)
      have he := column_equation S (a + n)
      have hi : a + Nat.succ n = a + n + 1 := by omega
      rw [hi]
      omega

/-- Bounded minimality selects the source-high already supplied by
ClassifiedExit. No source-high premise is added to the original caller. -/
theorem first_reignition_exists
    (S P : Nat → Nat) (K r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hrK : r < K) (hPSmall : ∀ i, i ≤ r → P i ≤ 9)
    (hReset : carry S 4 = 0)
    (hExists : ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i) :
    ∃ q, FirstSourceReignition S P K r q := by
  obtain ⟨i, hi4, hir, hiHigh⟩ := hExists
  have hr4 : 4 ≤ r := by omega
  have hBound : 4 + (r - 4) = r := by omega
  have hSearch := bounded_high S 4 (r - 4)
  rw [hBound] at hSearch
  rcases hSearch with hAll | hFound
  · have hiSmall := hAll i hi4 hir
    omega
  · obtain ⟨q, hq4, hqr, hqHigh, hBefore⟩ := hFound
    have hLow : ∀ v, 4 ≤ v → v ≤ q → carry S v = 0 := by
      intro v hv4 hvq
      have hv : 4 + (v - 4) = v := by omega
      have hh := zero_forward_from_reset S 4 (v - 4) hReset
        (by intro x hx4 hxv; apply hBefore x hx4; omega)
      rw [hv] at hh
      exact hh
    have hSource := nongrowing_low_image_ports S P K q hS hNG
      (by omega) (hSP q (by omega)) (hPSmall q hqr)
    rcases hSource with ⟨_hl, _hn, _hb, hInner, hCases⟩
    rcases hCases with hSmall | hNine | hHigh
    · have hs4 := hSmall.1
      omega
    · have hs9 := hNine.1
      omega
    · rcases hHigh with ⟨_h10, h14, hNext, hBack, hEq⟩
      have hZero := hLow q hq4 (by omega)
      exact ⟨q, hq4, hqr, hqHigh, h14, hBefore, hLow,
        hNext, hBack, hInner, by omega⟩

/-- The S9/P9 mixed predecessor remains a genuine alternative. -/
theorem first_reignition_predecessor
    (S P : Nat → Nat) (K r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hrK : r < K) (hPSmall : ∀ i, i ≤ r → P i ≤ 9)
    (hRe : FirstSourceReignition S P K r q) (hq5 : 5 ≤ q) :
    ((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
        P (q - 1) = 2 * S (q - 1) + 1) ∨
      (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
      P (q - 1) % 2 = 1 := by
  rcases hRe with ⟨_hq4, hqr, _h10, _h14, hBefore, hLow,
    _hNext, hBack, _hInner, _hEq⟩
  have hSmall := hBefore (q - 1) (by omega) (by omega)
  have hPreviousLow := hLow (q - 1) (by omega) (by omega)
  have hAt := nongrowing_low_image_ports S P K (q - 1) hS hNG
    (by omega) (hSP (q - 1) (by omega)) (hPSmall (q - 1) (by omega))
  have hIndex : q - 1 + 1 = q := by omega
  rcases hAt with ⟨_hl, _hn, _hb, _hi, hCases⟩
  rw [hIndex] at hCases
  rcases hCases with hSmallCase | hNine | hHigh
  · rcases hSmallCase with ⟨hs, _hn, hb, he⟩
    exact ⟨Or.inl ⟨hs, hb, by omega⟩, by omega⟩
  · rcases hNine with ⟨hs, h01 | h10 | h11⟩
    · rcases h01 with ⟨_hl0, _hi1, _hn0, hb, hp⟩
      exact ⟨Or.inr ⟨hs, hb, hp⟩, by omega⟩
    · have hl1 := h10.1
      omega
    · have hl1 := h11.1
      omega
  · have hs10 := hHigh.1
    omega

def ReignitionBeforeRows (s t : PrefixCut) (source p q z inner : Nat) : Prop :=
  (s.previousQ = 4 ∧ source = 10 ∧ p = 0 ∧ q = 0 ∧ z = 4 ∧ inner = 0 ∧
    s.qLow = 0 ∧ s.qBack = 0 ∧ s.zLow = 0 ∧ s.zBack = 0 ∧
    t.zLow = 0 ∧ t.zBack = 1) ∨
  (s.previousQ = 14 ∧ source = 14 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 1 ∧
    s.qLow = 1 ∧ s.qBack = 1 ∧ s.zLow = 1 ∧ s.zBack = 1 ∧
    t.zLow = 1 ∧ t.zBack = 0) ∨
  (s.previousQ = 18 ∧ source = 10 ∧ p = 0 ∧ q = 0 ∧ z = 9 ∧ inner = 0 ∧
    s.qLow = 1 ∧ s.qBack = 0 ∧
    ((s.zLow = 1 ∧ s.zBack = 0 ∧ t.zLow = 1 ∧ t.zBack = 0) ∨
      (s.zLow = 0 ∧ s.zBack = 1 ∧ t.zLow = 0 ∧ t.zBack = 1))) ∨
  (s.previousQ = 18 ∧ source = 13 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 1 ∧
    s.qLow = 1 ∧ s.qBack = 1 ∧ s.zLow = 0 ∧ s.zBack = 1 ∧
    t.zLow = 1 ∧ t.zBack = 1)

private theorem y01_previous_values (s : PrefixCut)
    (hI : PrefixInvariant s) (hLow : s.yLow = 0)
    (hBack : s.yBack = 1) (hPBack : s.pBack = 0) :
    s.previousQ = 0 ∨ s.previousQ = 4 ∨
      s.previousQ = 14 ∨ s.previousQ = 18 := by
  have hShape := invariant_y01_shape s hI hLow hBack
  rcases hShape.2 with h0 | h4 | h18 | h14 | h9 | h13 | h5
  · exact Or.inl h0.2.1
  · exact Or.inr (Or.inl h4.2.1)
  · exact Or.inr (Or.inr (Or.inr h18.2.1))
  · exact Or.inr (Or.inr (Or.inl h14.2.1))
  · have hp := h9.1
    omega
  · have hp := h13.1
    omega
  · have hp := h5.1
    omega

private theorem nine_reignition_rows
    (s t : PrefixCut) (source p q z inner : Nat)
    (hEdge : UpperEdge s t p q z 9) (hI : PrefixInvariant s)
    (hLow : s.yLow = 0) (hBack : s.yBack = 1)
    (hPBack : s.pBack = 0) (hEven : q % 2 = 0)
    (hPrev : s.previousQ = 4 ∨ s.previousQ = 14 ∨ s.previousQ = 18)
    (hSource : 10 ≤ source) (hSourceUpper : source ≤ 14)
    (hInner : inner ≤ 1) (hImage : p + 20 = 2 * source + inner) :
    ReignitionBeforeRows s t source p q z inner := by
  have hShape := invariant_y01_shape s hI hLow hBack
  rcases hEdge with ⟨_hs, ht, hp, hq, hz, hy, hNextQ, hPB,
    hQL, hQB, hZL, hZB, hYL, hYB, hPQ, hQZ, hZY⟩
  rcases ht with ⟨_htPrev, htPB, htQL, htQB, htZL, htZB, htYL, htYB⟩
  rcases hShape with ⟨hs, hCases⟩
  rcases hs with ⟨hsPrev, hsPB, hsQL, hsQB, hsZL, hsZB, hsYL, hsYB⟩
  have hQBcases : s.qBack = 0 ∨ s.qBack = 1 := by omega
  rcases hCases with h0 | h4 | h18 | h14 | h9 | h13 | h5
  · have hPrevious := h0.2.1
    rcases hPrev with hh | hh | hh <;> omega
  · rcases h4 with ⟨_hp0, hPrev4, hQL0, hZL0, hZB0⟩
    unfold ReignitionBeforeRows
    exact Or.inl (by omega)
  · rcases h18 with ⟨_hp0, hPrev18, hQL1, hZ⟩
    rcases hZ with ⟨hZL1, hZB0⟩ | ⟨hZL0, hZB1⟩
    · unfold ReignitionBeforeRows
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · rcases hQBcases with hQB0 | hQB1
      · unfold ReignitionBeforeRows
        exact Or.inr (Or.inr (Or.inl (by omega)))
      · unfold ReignitionBeforeRows
        exact Or.inr (Or.inr (Or.inr (by omega)))
  · rcases h14 with ⟨_hp0, hPrev14, hQL1, hZL1, hZB1⟩
    unfold ReignitionBeforeRows
    exact Or.inr (Or.inl (by omega))
  · have hp1 := h9.1
    omega
  · have hp1 := h13.1
    omega
  · have hp1 := h5.1
    omega

def ReignitionAtExitRows (source p q z y inner : Nat) : Prop :=
  (source = 11 ∧ p = 3 ∧ q = 7 ∧ z = 16 ∧ (y = 12 ∨ y = 13) ∧ inner = 1) ∨
  (source = 14 ∧ p = 8 ∧ q = 16 ∧ z = 16 ∧ (y = 12 ∨ y = 13) ∧ inner = 0) ∨
  (source = 12 ∧ p = 4 ∧ q = 8 ∧ z = 17 ∧ y = 14 ∧ inner = 0) ∨
  (source = 14 ∧ p = 8 ∧ q = 17 ∧ z = 17 ∧ y = 14 ∧ inner = 0)

private theorem at_exit_reignition_rows
    (s t : PrefixCut) (source p q z y inner : Nat)
    (hFamily : HighExitFamilies s t p q z y) (hBound : PrefixBounded t)
    (hPrev : s.previousQ = 18) (hInner : inner ≤ 1)
    (hImage : p + 20 = 2 * source + inner) :
    ReignitionAtExitRows source p q z y inner := by
  rcases hBound with ⟨_htPrev, htPB, _htQL, _htQB, _htZL, htZB, _htYL, _htYB⟩
  rcases hFamily with ⟨hCommon, hCases⟩
  rcases hCommon with ⟨hp0, hp8, hy12, hy14, _hpBack, _hyLow, _hyBack, _hyNext, hPQ⟩
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
  · have h0' := h0.1
    omega
  · have h0' := h1.1
    omega
  · have h4' := h2.1
    omega
  · have h4' := h3.1
    omega
  · rcases h4 with ⟨_hp18, _hQL, _hQB, _hZL, _hZB,
      _htQL, _htZL, hQZ, hz16, hz17, hYZ⟩
    unfold ReignitionAtExitRows
    omega
  · rcases h5 with ⟨_hp18, _hQL, _hQB, _hZL, _hZB,
      _htQL, _htZL, hQZ, hz16, hz17, hYZ⟩
    unfold ReignitionAtExitRows
    omega

def ReignitionRefinement (S P Q Z Y A : Nat → Nat) (K m j r q : Nat) : Prop :=
  ClassifiedExit S P Q Z Y A K m j r ∧
  FirstSourceReignition S P K r q ∧
  PrefixInvariant (samePrefixCut P Q Z Y K q) ∧
  UpperEdge (samePrefixCut P Q Z Y K q)
    (samePrefixCut P Q Z Y K (q + 1)) (P q) (Q q) (Z q) (Y q) ∧
  backCarry P K q = 0 ∧
  (∀ i, i < r → Q i % 2 = 0) ∧
  (q = 4 → S 3 = 0 ∧ P 3 = 2 ∧ Q 3 = 4 ∧
    S 4 = 10 ∧ P 4 = 0 ∧ Q 4 = 0 ∧ Z 4 = 4 ∧ Y 4 = 9) ∧
  (5 ≤ q →
    (((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
        P (q - 1) = 2 * S (q - 1) + 1) ∨
      (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
      P (q - 1) % 2 = 1 ∧ (Q (q - 1) = 14 ∨ Q (q - 1) = 18))) ∧
  (q < r → Y q = 9 ∧
    ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
      (samePrefixCut P Q Z Y K (q + 1))
      (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1))) ∧
  (q = r → Q (q - 1) = 18 ∧
    (S (q - 1) = 4 ∨ S (q - 1) = 9) ∧
    ReignitionAtExitRows (S q) (P q) (Q q) (Z q) (Y q)
      (backCarry S K (q + 1)))

/-- The source-high exists by the classified Z16/17 branch. The
first-reset image equation is inherited unchanged at column3. -/
theorem reignition_for_large_z_exit
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r) (hLarge : 16 ≤ Z r) :
    ∃ q, ReignitionRefinement S P Q Z Y A K m j r q := by
  have hClass0 := hClass
  rcases hClass with ⟨hrj, hrm, hExit, _hColumn, hEdgeR, hFamilyR, _hSourceR,
    _hMatchedR, _hRangeR, _hPreviousR, _hBeforeR, _hAtR, _hFourteenR, _hFarR, hHigh⟩
  have hExists := hHigh hLarge
  have hr5 := first_exit_large_z_after_four P Q Z Y A K m r
    hRows hFirst hInitial hExit hrm hFamilyR hLarge
  have hNotNine := upper_family_Q_not_nine _ _ _ _ _ _ hFamilyR
  have hEven := before_exit_even P Q Z Y A K m r hRows hFirst hrm hNotNine
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have hPSmall : ∀ i, i ≤ r → P i ≤ 9 := by
    intro i hir
    exact hFirst.before i (by omega)
  obtain ⟨q, hRe⟩ := first_reignition_exists S P K r hS hNG hSP
    hrK hPSmall hReset hExists
  have hRe0 := hRe
  rcases hRe with ⟨hq4, hqr, hSource10, hSource14, _hBeforeS,
    _hLowS, _hNextS, hBackS, hInnerS, hImageS⟩
  have hqm : q < m := by omega
  have hCutQ := bad_order_genuine_cut P Q Z Y A K m q
    hRows hFirst hInitial
    (by intro i hi hiq; exact hBand i hi (by omega)) (by omega) hqm
  have hPBack : backCarry P K q = 0 := by
    have he := hCutQ.reflected_outer
    have hz := hEven (q - 1) (by omega)
    change carry P (K - q) = 0
    omega
  have hEdgeQ := same_upper_edge P Q Z Y A K m q hRows hFirst (by omega) hqm
  have hYPorts := hExit.cuts q (by omega) hqr
  have hPreviousP := zero_back_predecessor P Q Z Y A K m q
    hRows hFirst (by omega) hqm hPBack
  have hPreviousValues : Q (q - 1) = 0 ∨ Q (q - 1) = 4 ∨
      Q (q - 1) = 14 ∨ Q (q - 1) = 18 :=
    y01_previous_values (samePrefixCut P Q Z Y K q)
    hCutQ.prefix_certificate hYPorts.1 hYPorts.2 hPBack
  have hAfterFive : 5 ≤ q →
      (((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
          P (q - 1) = 2 * S (q - 1) + 1) ∨
        (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
        P (q - 1) % 2 = 1 ∧ (Q (q - 1) = 14 ∨ Q (q - 1) = 18)) := by
    intro hq5
    have hPred := first_reignition_predecessor S P K r q hS hNG hSP
      hrK hPSmall hRe0 hq5
    have hOdd := hPred.2
    have he := hPreviousP.2
    have hCases : Q (q - 1) = 14 ∨ Q (q - 1) = 18 := by
      rcases hPreviousValues with h0 | h4 | h14 | h18
      · omega
      · omega
      · exact Or.inl h14
      · exact Or.inr h18
    exact ⟨hPred.1, hOdd, hCases⟩
  have hAtFour : q = 4 → S 3 = 0 ∧ P 3 = 2 ∧ Q 3 = 4 := by
    intro heq
    have hb4 : backCarry S K 4 = 1 := by simpa only [heq] using hBackS
    have hPrevEq := hPreviousP.2
    have hPrevCases := hPreviousValues
    rw [heq] at hPrevEq hPrevCases
    simp only [Nat.reduceSub] at hPrevEq hPrevCases
    rcases hPrevCases with h0 | h4 | h14 | h18 <;> omega
  have hPrevAllowed :
      Q (q - 1) = 4 ∨ Q (q - 1) = 14 ∨ Q (q - 1) = 18 := by
    by_cases heq : q = 4
    · apply Or.inl
      simpa only [heq, Nat.reduceSub] using (hAtFour heq).2.2
    · exact Or.inr ((hAfterFive (by omega)).2.2)
  have hBeforeRows : q < r → Y q = 9 ∧
      ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
        (samePrefixCut P Q Z Y K (q + 1))
        (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1)) := by
    intro hqrStrict
    have hY9 := hExit.before q (by omega) hqrStrict
    refine ⟨hY9, ?_⟩
    exact nine_reignition_rows _ _ _ _ _ _ _
      (by simpa only [hY9] using hEdgeQ) hCutQ.prefix_certificate
      hYPorts.1 hYPorts.2 hPBack (hEven q hqrStrict) hPrevAllowed
      hSource10 hSource14 hInnerS hImageS
  refine ⟨q, hClass0, hRe0, hCutQ.prefix_certificate, hEdgeQ, hPBack, hEven,
    ?_, hAfterFive, hBeforeRows, ?_⟩
  · intro heq
    have hHead := hAtFour heq
    have hBefore := hBeforeRows (by omega)
    have hY4 : Y 4 = 9 := by simpa only [heq] using hBefore.1
    have hCases := hBefore.2
    rw [heq] at hCases
    rcases hCases with h0 | h1 | h2 | h3
    · rcases h0 with ⟨_hp4, hs10, hp0, hq0, hz4, _hInner,
        _hQL, _hQB, _hZL, _hZB, _htZL, _htZB⟩
      exact ⟨hHead.1, hHead.2.1, hHead.2.2, hs10, hp0, hq0, hz4, hY4⟩
    · have hPrev14 : Q 3 = 14 := h1.1
      have hPrev4 := hHead.2.2
      omega
    · have hPrev18 : Q 3 = 18 := h2.1
      have hPrev4 := hHead.2.2
      omega
    · have hPrev18 : Q 3 = 18 := h3.1
      have hPrev4 := hHead.2.2
      omega
  · intro heq
    have hFq : HighExitFamilies (samePrefixCut P Q Z Y K q)
        (samePrefixCut P Q Z Y K (q + 1)) (P q) (Q q) (Z q) (Y q) := by
      simpa only [heq] using hFamilyR
    have hZq : 16 ≤ Z q := by simpa only [heq] using hLarge
    have hPrevious18 : Q (q - 1) = 18 :=
      (families_large_z _ _ _ _ _ _ hFq hZq).1
    have hPPrevious9 : P (q - 1) = 9 := by
      have he := hPreviousP.2
      omega
    have hPre := hAfterFive (by omega)
    have hSPrevious : S (q - 1) = 4 ∨ S (q - 1) = 9 := by
      rcases hPre.1 with hLow | hNine
      · rcases hLow with ⟨_hs4, _hb0, hEq⟩
        exact Or.inl (by omega)
      · exact Or.inr hNine.1
    exact ⟨hPrevious18, hSPrevious,
      at_exit_reignition_rows _ _ _ _ _ _ _ _
        hFq hEdgeQ.2.1 hPrevious18 hInnerS hImageS⟩

/-- A frozen six-edge local port history uses the old delta-zero prelude
and first cycle edge, then the already sealed S12 exit. It is not a
symmetric Admissible word or an actual196 trajectory. -/
theorem frozen_local_first_S12_path :
    EarlierEdge (witnessCut 6) (witnessCut 7) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 7) (witnessCut 8) 0 0 0 9 9 ∧
    EarlierEdge (witnessCut 8) (witnessCut 9) 1 2 4 4 9 ∧
    EarlierEdge (witnessCut 9) (witnessCut 0) 0 0 0 4 9 ∧
    EarlierEdge (witnessCut 0) (witnessCut 1) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 1) localExitCut 12 4 8 17 14 ∧
    (witnessCut 7).sourceLow = 0 ∧ (witnessCut 7).sourceBack = 0 ∧
    (0 ≤ 9 ∧ 1 ≤ 9 ∧ 0 ≤ 9 ∧ 4 ≤ 9 ∧ 10 ≤ 12) := by
  rcases reset_delta_zero_prelude with
    ⟨h34, h45, h56, h67, _hSourceLow3, _hSourceBack3, hReset, hDelta, _hImage⟩
  exact ⟨h34, h45, h56, h67, four_cycle.1, local_predeparture_exit.1,
    hReset, hDelta, by omega⟩

#print axioms upper_family_Q_not_nine
#print axioms before_exit_even
#print axioms FirstSourceReignition
#print axioms first_reignition_exists
#print axioms first_reignition_predecessor
#print axioms ReignitionBeforeRows
#print axioms ReignitionAtExitRows
#print axioms ReignitionRefinement
#print axioms reignition_for_large_z_exit
#print axioms frozen_local_first_S12_path

/-- A supplied SAME first reignition strictly before the classified exit
has the full existing refinement, without a large-Z hypothesis.
The equality-at-exit implication is vacuous; no first-high witness is
reselected and no original caller premise is added. -/
theorem reignition_refinement_before_exit
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hRe : FirstSourceReignition S P K r q) (hqrStrict : q < r) :
    ReignitionRefinement S P Q Z Y A K m j r q := by
  have hClass0 := hClass
  rcases hClass with ⟨hrj, hrm, hExit, _hColumn, _hEdgeR, hFamilyR, _hSourceR,
    _hMatchedR, _hRangeR, _hPreviousR, _hBeforeR, _hAtR, _hFourteenR, _hFarR, _hHigh⟩
  have hNotNine := upper_family_Q_not_nine _ _ _ _ _ _ hFamilyR
  have hEven := before_exit_even P Q Z Y A K m r hRows hFirst hrm hNotNine
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have hPSmall : ∀ i, i ≤ r → P i ≤ 9 := by
    intro i hir
    exact hFirst.before i (by omega)
  have hRe0 := hRe
  rcases hRe with ⟨hq4, hqr, hSource10, hSource14, _hBeforeS,
    _hLowS, _hNextS, hBackS, hInnerS, hImageS⟩
  have hqm : q < m := by omega
  have hCutQ := bad_order_genuine_cut P Q Z Y A K m q
    hRows hFirst hInitial
    (by intro i hi hiq; exact hBand i hi (by omega)) (by omega) hqm
  have hPBack : backCarry P K q = 0 := by
    have he := hCutQ.reflected_outer
    have hz := hEven (q - 1) (by omega)
    change carry P (K - q) = 0
    omega
  have hEdgeQ := same_upper_edge P Q Z Y A K m q hRows hFirst (by omega) hqm
  have hYPorts := hExit.cuts q (by omega) hqr
  have hPreviousP := zero_back_predecessor P Q Z Y A K m q
    hRows hFirst (by omega) hqm hPBack
  have hPreviousValues : Q (q - 1) = 0 ∨ Q (q - 1) = 4 ∨
      Q (q - 1) = 14 ∨ Q (q - 1) = 18 :=
    y01_previous_values (samePrefixCut P Q Z Y K q)
    hCutQ.prefix_certificate hYPorts.1 hYPorts.2 hPBack
  have hAfterFive : 5 ≤ q →
      (((S (q - 1) ≤ 4 ∧ backCarry S K (q - 1) = 0 ∧
          P (q - 1) = 2 * S (q - 1) + 1) ∨
        (S (q - 1) = 9 ∧ backCarry S K (q - 1) = 1 ∧ P (q - 1) = 9)) ∧
        P (q - 1) % 2 = 1 ∧ (Q (q - 1) = 14 ∨ Q (q - 1) = 18)) := by
    intro hq5
    have hPred := first_reignition_predecessor S P K r q hS hNG hSP
      hrK hPSmall hRe0 hq5
    have hOdd := hPred.2
    have he := hPreviousP.2
    have hCases : Q (q - 1) = 14 ∨ Q (q - 1) = 18 := by
      rcases hPreviousValues with h0 | h4 | h14 | h18
      · omega
      · omega
      · exact Or.inl h14
      · exact Or.inr h18
    exact ⟨hPred.1, hOdd, hCases⟩
  have hAtFour : q = 4 → S 3 = 0 ∧ P 3 = 2 ∧ Q 3 = 4 := by
    intro heq
    have hb4 : backCarry S K 4 = 1 := by simpa only [heq] using hBackS
    have hPrevEq := hPreviousP.2
    have hPrevCases := hPreviousValues
    rw [heq] at hPrevEq hPrevCases
    simp only [Nat.reduceSub] at hPrevEq hPrevCases
    rcases hPrevCases with h0 | h4 | h14 | h18 <;> omega
  have hPrevAllowed :
      Q (q - 1) = 4 ∨ Q (q - 1) = 14 ∨ Q (q - 1) = 18 := by
    by_cases heq : q = 4
    · apply Or.inl
      simpa only [heq, Nat.reduceSub] using (hAtFour heq).2.2
    · exact Or.inr ((hAfterFive (by omega)).2.2)
  have hBeforeRows : q < r → Y q = 9 ∧
      ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
        (samePrefixCut P Q Z Y K (q + 1))
        (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1)) := by
    intro hqrStrict
    have hY9 := hExit.before q (by omega) hqrStrict
    refine ⟨hY9, ?_⟩
    exact nine_reignition_rows _ _ _ _ _ _ _
      (by simpa only [hY9] using hEdgeQ) hCutQ.prefix_certificate
      hYPorts.1 hYPorts.2 hPBack (hEven q hqrStrict) hPrevAllowed
      hSource10 hSource14 hInnerS hImageS
  refine ⟨hClass0, hRe0, hCutQ.prefix_certificate, hEdgeQ, hPBack, hEven,
    ?_, hAfterFive, hBeforeRows, ?_⟩
  · intro heq
    have hHead := hAtFour heq
    have hBefore := hBeforeRows hqrStrict
    have hY4 : Y 4 = 9 := by simpa only [heq] using hBefore.1
    have hCases := hBefore.2
    rw [heq] at hCases
    rcases hCases with h0 | h1 | h2 | h3
    · rcases h0 with ⟨_hp4, hs10, hp0, hq0, hz4, _hInner,
        _hQL, _hQB, _hZL, _hZB, _htZL, _htZB⟩
      exact ⟨hHead.1, hHead.2.1, hHead.2.2, hs10, hp0, hq0, hz4, hY4⟩
    · have hPrev14 : Q 3 = 14 := h1.1
      have hPrev4 := hHead.2.2
      omega
    · have hPrev18 : Q 3 = 18 := h2.1
      have hPrev4 := hHead.2.2
      omega
    · have hPrev18 : Q 3 = 18 := h3.1
      have hPrev4 := hHead.2.2
      omega
  · intro heq
    omega

#print axioms reignition_refinement_before_exit

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
