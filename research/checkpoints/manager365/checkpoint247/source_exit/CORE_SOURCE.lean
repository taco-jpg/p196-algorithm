import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore

/-!
Classification of the first Y-high at the SAME r <= j < m.
The existing public prefix invariant is projected, not regenerated.
The r<j branch has Y=14; the r=j branch retains Y=12,13,14 and its
actual A value. All source alternatives and true reflected widths remain.
SOURCE_ONLY_UNCOMPILED. No symmetric-word existence or original196 claim.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore

set_option autoImplicit false
set_option Elab.async false

/-- The actual P/Q/Z/Y edge, with no A=9 equation appended. -/
def UpperEdge (s t : PrefixCut) (p q z y : Nat) : Prop :=
  PrefixBounded s ∧ PrefixBounded t ∧
  p ≤ 9 ∧ q ≤ 18 ∧ z ≤ 18 ∧ y ≤ 18 ∧
  t.previousQ = q ∧
  s.pBack = (p + t.pBack) / 10 ∧
  t.qLow = (q + s.qLow) / 10 ∧ s.qBack = (q + t.qBack) / 10 ∧
  t.zLow = (z + s.zLow) / 10 ∧ s.zBack = (z + t.zBack) / 10 ∧
  t.yLow = (y + s.yLow) / 10 ∧ s.yBack = (y + t.yBack) / 10 ∧
  q + 10 * s.pBack = 2 * p + t.pBack ∧
  z + 10 * (t.qLow + (s.previousQ + s.qBack) / 10) =
    q + s.previousQ + s.qLow + s.qBack ∧
  y + 10 * (t.zLow + s.zBack) = 2 * z + s.zLow + t.zBack

private theorem actual_cut_bounded
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i ≤ K) :
    PrefixBounded (samePrefixCut P Q Z Y K i) := by
  have cp := carry_bounded P K hRows.p_admissible.2.2.1
  have cq := carry_bounded Q K hRows.w_admissible.2.2.1
  have cz := carry_bounded Z (K + 1) hRows.z_admissible.2.2.1
  have cy := carry_bounded Y (K + 1) hRows.y_admissible.2.2.1
  exact ⟨hRows.w_admissible.2.2.1 (i - 1) (by omega),
    cp (K - i) (by omega), cq i hi, cq (K - i) (by omega),
    cz i (by omega), cz (K + 1 - i) (by omega),
    cy i (by omega), cy (K + 1 - i) (by omega)⟩

private theorem actual_next_safe
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i ≤ K) :
    PrefixSafe (samePrefixCut P Q Z Y K i) := by
  constructor
  · rintro ⟨hp, hl, hb, hzl, hzb⟩
    exact Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
      Q Z K i hRows.w_admissible hRows.z_admissible hRows.w_growth hRows.wz_columns
      hi0 hi ⟨hp, hl, hb, hzl, hzb⟩
  · rintro ⟨hp, hl, hb, hzl, hzb⟩
    exact Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible
      Q Z K i hRows.w_admissible hRows.z_admissible hRows.w_growth hRows.wz_columns
      hi0 hi ⟨hp, hl, hb, hzl, hzb⟩

theorem same_upper_edge
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hr3 : 3 ≤ r) (hrm : r < m) :
    UpperEdge (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r) := by
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have tp := folded_carry_transition P K r hrK hRows.p_admissible.2.2.2.1
  have tq := folded_carry_transition Q K r hrK hRows.w_admissible.2.2.2.1
  have tz := folded_carry_transition Z (K + 1) r (by omega) hRows.z_admissible.2.2.2.1
  have ty := folded_carry_transition Y (K + 1) r (by omega) hRows.y_admissible.2.2.2.1
  have ixP : K - (r + 1) = K - 1 - r := by omega
  have ixZ : K + 1 - (r + 1) = K + 1 - 1 - r := by omega
  have hpq := next_column_no_overflow P K r hrK
    hRows.p_admissible.2.2.2.1 hRows.p_nongrowth
  rw [hRows.pw_columns r hrK,
    hFirst.low_carries r (by omega), hFirst.low_carries (r + 1) (by omega)] at hpq
  have hpq' : Q r + 10 * carry P (K - r) =
      2 * P r + carry P (K - (r + 1)) := by
    simpa only [ixP, Nat.zero_add, Nat.add_zero] using hpq
  have tqprev := (folded_carry_transition Q K (r - 1)
    (by omega) hRows.w_admissible.2.2.2.1).2
  have ixPrevOuter : K - (r - 1) = K - r + 1 := by omega
  have ixPrevInner : K - 1 - (r - 1) = K - r := by omega
  rw [ixPrevOuter, ixPrevInner] at tqprev
  have hqz := next_column_overflow_interior Q K r (by omega) hrK
    hRows.w_admissible.2.2.2.1 hRows.w_growth
  rw [hRows.wz_columns r (by omega), tqprev] at hqz
  have hzy := next_column_no_overflow Z (K + 1) r (by omega)
    hRows.z_admissible.2.2.2.1 hRows.z_nongrowth
  rw [hRows.zy_columns r (by omega)] at hzy
  refine ⟨actual_cut_bounded P Q Z Y A K r hRows (by omega) (by omega),
    actual_cut_bounded P Q Z Y A K (r + 1) hRows (by omega) (by omega),
    hFirst.before r hrm, hRows.w_admissible.2.2.1 r hrK,
    hRows.z_admissible.2.2.1 r (by omega),
    hRows.y_admissible.2.2.1 r (by omega),
    ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_, hpq', hqz, ?_⟩
  · simp only [samePrefixCut, Nat.add_sub_cancel]
  · simpa only [samePrefixCut, ixP] using tp.2
  · simpa only [samePrefixCut, ixP] using tq.2
  · simpa only [samePrefixCut, ixZ] using tz.2
  · simpa only [samePrefixCut, ixZ] using ty.2
  · simpa only [samePrefixCut, ixZ] using hzy

/-- A compact projection of the already fixed 64-entry public invariant. -/
def Y01Shape (s : PrefixCut) : Prop :=
  PrefixBounded s ∧
    ((s.pBack = 0 ∧ s.previousQ = 0 ∧ s.qLow = 0 ∧
        ((s.zLow = 1 ∧ s.zBack = 0) ∨ (s.zLow = 0 ∧ s.zBack = 1))) ∨
      (s.pBack = 0 ∧ s.previousQ = 4 ∧ s.qLow = 0 ∧
        s.zLow = 0 ∧ s.zBack = 0) ∨
      (s.pBack = 0 ∧ s.previousQ = 18 ∧ s.qLow = 1 ∧
        ((s.zLow = 1 ∧ s.zBack = 0) ∨ (s.zLow = 0 ∧ s.zBack = 1))) ∨
      (s.pBack = 0 ∧ s.previousQ = 14 ∧ s.qLow = 1 ∧
        s.zLow = 1 ∧ s.zBack = 1) ∨
      (s.pBack = 1 ∧ s.previousQ = 9 ∧
        ((s.qLow = 0 ∧ s.qBack = 0) ∨ (s.qLow = 1 ∧ s.qBack = 1)) ∧
        ((s.zLow = 1 ∧ s.zBack = 0) ∨ (s.zLow = 0 ∧ s.zBack = 1))) ∨
      (s.pBack = 1 ∧ s.previousQ = 13 ∧ s.qLow = 1 ∧
        s.zLow = 0 ∧ s.zBack = 0) ∨
      (s.pBack = 1 ∧ s.previousQ = 5 ∧ s.qLow = 0 ∧
        s.zLow = 1 ∧ s.zBack = 1))

theorem invariant_y01_shape (s : PrefixCut)
    (hI : PrefixInvariant s) (hLow : s.yLow = 0) (hBack : s.yBack = 1) :
    Y01Shape s := by
  obtain ⟨i, rfl⟩ := hI
  revert hLow hBack
  revert i
  unfold Y01Shape PrefixBounded
  set_option maxRecDepth 20000 in
    decide +kernel

/-- Six correlated upper families. The bounded free target ports stay
in UpperEdge; no target Q-reflected or Y-reflected bit is chosen here. -/
def HighExitFamilies (s t : PrefixCut) (p q z y : Nat) : Prop :=
  (1 ≤ p ∧ p ≤ 8 ∧ 12 ≤ y ∧ y ≤ 14 ∧
    s.pBack = 0 ∧ s.yLow = 0 ∧ s.yBack = 1 ∧ t.yLow = 1 ∧
    q = 2 * p + t.pBack) ∧
  ((s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 0 ∧
      s.zLow = 1 ∧ s.zBack = 0 ∧ t.qLow = 0 ∧ t.zLow = 0 ∧
      q = z ∧ 5 ≤ z ∧ z ≤ 6 ∧ y = 2 * z + 1 + t.zBack) ∨
    (s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      s.zLow = 1 ∧ s.zBack = 0 ∧ t.qLow = 1 ∧ t.zLow = 0 ∧
      q = z + 9 ∧ 5 ≤ z ∧ z ≤ 6 ∧ y = 2 * z + 1 + t.zBack) ∨
    (s.previousQ = 4 ∧ s.qLow = 0 ∧ s.qBack = 0 ∧
      s.zLow = 0 ∧ s.zBack = 0 ∧ t.qLow = 0 ∧ t.zLow = 0 ∧
      z = q + 4 ∧ 6 ≤ z ∧ z ≤ 7 ∧ y = 2 * z + t.zBack) ∨
    (s.previousQ = 4 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      s.zLow = 0 ∧ s.zBack = 0 ∧ t.qLow = 1 ∧ t.zLow = 0 ∧
      q = z + 5 ∧ 6 ≤ z ∧ z ≤ 7 ∧ y = 2 * z + t.zBack) ∨
    (s.previousQ = 18 ∧ s.qLow = 1 ∧ s.qBack = 0 ∧
      s.zLow = 0 ∧ s.zBack = 1 ∧ t.qLow = 0 ∧ t.zLow = 1 ∧
      z = q + 9 ∧ 16 ≤ z ∧ z ≤ 17 ∧ y + 20 = 2 * z + t.zBack) ∨
    (s.previousQ = 18 ∧ s.qLow = 1 ∧ s.qBack = 1 ∧
      s.zLow = 0 ∧ s.zBack = 1 ∧ t.qLow = 1 ∧ t.zLow = 1 ∧
      z = q ∧ 16 ≤ z ∧ z ≤ 17 ∧ y + 20 = 2 * z + t.zBack))

/-- Only the fixed invariant projection and actual scalar balances are
used. Next-cut safety is the existing growing-nine obstruction. -/
theorem upper_high_exit_families (s t : PrefixCut) (p q z y : Nat)
    (hEdge : UpperEdge s t p q z y) (hI : PrefixInvariant s)
    (hLow : s.yLow = 0) (hBack : s.yBack = 1)
    (hLower : 12 ≤ y) (hUpper : y ≤ 14) (hSafe : PrefixSafe t) :
    HighExitFamilies s t p q z y := by
  have hShape := invariant_y01_shape s hI hLow hBack
  rcases hEdge with ⟨_hs, ht, hp, hq, hz, hy, hPrev, hPB,
    hQL, hQB, hZL, hZB, hYL, hYB, hPQ, hQZ, hZY⟩
  rcases ht with ⟨_htPrev, htPB, htQL, htQB, htZL, htZB, htYL, htYB⟩
  rcases hShape with ⟨hs, hCases⟩
  rcases hs with ⟨hsPrev, hsPB, hsQL, hsQB, hsZL, hsZB, hsYL, hsYB⟩
  have hQBcases : s.qBack = 0 ∨ s.qBack = 1 := by omega
  rcases hCases with h0 | h4 | h18 | h14 | h9 | h13 | h5
  · rcases h0 with ⟨hPB0, hPrev0, hQL0, hZ⟩
    rcases hZ with ⟨hZL1, hZB0⟩ | ⟨hZL0, hZB1⟩
    · rcases hQBcases with hQB0 | hQB1
      · unfold HighExitFamilies
        exact ⟨by omega, Or.inl (by omega)⟩
      · unfold HighExitFamilies
        exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
    · omega
  · rcases h4 with ⟨hPB0, hPrev4, hQL0, hZL0, hZB0⟩
    rcases hQBcases with hQB0 | hQB1
    · unfold HighExitFamilies
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · unfold HighExitFamilies
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  · rcases h18 with ⟨hPB0, hPrev18, hQL1, hZ⟩
    rcases hZ with ⟨hZL1, hZB0⟩ | ⟨hZL0, hZB1⟩
    · omega
    · rcases hQBcases with hQB0 | hQB1
      · unfold HighExitFamilies
        exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))⟩
      · unfold HighExitFamilies
        exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩
  · rcases h14 with ⟨hPB0, hPrev14, hQL1, hZL1, hZB1⟩
    omega
  · rcases h9 with ⟨hPB1, hPrev9, hQ, hZ⟩
    rcases hQ with ⟨hQL0, hQB0⟩ | ⟨hQL1, hQB1⟩ <;>
      rcases hZ with ⟨hZL1, hZB0⟩ | ⟨hZL0, hZB1⟩ <;> omega
  · rcases h13 with ⟨hPB1, hPrev13, hQL1, hZL0, hZB0⟩
    omega
  · rcases h5 with ⟨hPB1, hPrev5, hQL0, hZL1, hZB1⟩
    rcases hQBcases with hQB0 | hQB1
    · omega
    · have hForbidden : t.previousQ = 9 ∧ t.qLow = 0 ∧
          t.qBack = 1 ∧ t.zLow = 1 ∧ t.zBack = 1 := by omega
      exact False.elim (hSafe.1 hForbidden)

def Y14CoefficientRows (p q z previousQ : Nat) : Prop :=
  (p = 3 ∧ q = 6 ∧ z = 6 ∧ previousQ = 0) ∨
  (p = 7 ∧ q = 15 ∧ z = 6 ∧ previousQ = 0) ∨
  (p = 1 ∧ q = 3 ∧ z = 7 ∧ previousQ = 4) ∨
  (p = 6 ∧ q = 12 ∧ z = 7 ∧ previousQ = 4) ∨
  (p = 4 ∧ q = 8 ∧ z = 17 ∧ previousQ = 18) ∨
  (p = 8 ∧ q = 17 ∧ z = 17 ∧ previousQ = 18)

theorem families_at_fourteen (s t : PrefixCut) (p q z : Nat)
    (hBound : PrefixBounded t) (h : HighExitFamilies s t p q z 14) :
    Y14CoefficientRows p q z s.previousQ := by
  rcases hBound with ⟨_hPrev, hPB, _hQL, _hQB, _hZL, hZB, _hYL, _hYB⟩
  rcases h with ⟨hCommon, hCases⟩
  rcases hCommon with ⟨_hp0, _hp8, _hy0, _hy1, _hsPB, _hsYL, _hsYB, _htYL, hPQ⟩
  unfold Y14CoefficientRows
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h1 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h2 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h3 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h4 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h5 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega

theorem matched_source_image (S P : Nat → Nat) (K r : Nat)
    (h : LowImagePorts S P K r) (hPositive : 1 ≤ P r) (hSmall : P r ≤ 8) :
    carry S (r + 1) = backCarry S K r ∧
      ((S r ≤ 4 ∧ carry S (r + 1) = 0 ∧ backCarry S K r = 0 ∧
          P r = 2 * S r + carry S r + backCarry S K (r + 1)) ∨
        (10 ≤ S r ∧ S r ≤ 14 ∧ carry S (r + 1) = 1 ∧ backCarry S K r = 1 ∧
          P r + 20 = 2 * S r + carry S r + backCarry S K (r + 1))) := by
  rcases h with ⟨_hL, _hN, _hB, _hI, hCases⟩
  rcases hCases with hLow | hNine | hHigh
  · rcases hLow with ⟨hS, hN, hB, hE⟩
    exact ⟨by omega, Or.inl ⟨hS, hN, hB, hE⟩⟩
  · rcases hNine with ⟨_hS, h01 | h10 | h11⟩
    · have hp := h01.2.2.2.2
      omega
    · have hp := h10.2.2.2.2
      omega
    · have hp := h11.2.2.2.2
      omega
  · rcases hHigh with ⟨hS0, hS1, hN, hB, hE⟩
    exact ⟨by omega, Or.inr ⟨hS0, hS1, hN, hB, hE⟩⟩

/-- The actual source coefficients for the six Y=14 rows.
Input low/reflected bits remain correlated by LowImagePorts. -/
theorem y14_source_values (S P : Nat → Nat) (K r : Nat)
    (h : LowImagePorts S P K r) :
    (P r = 3 → S r = 1 ∨ S r = 11) ∧
    (P r = 7 → S r = 3 ∨ S r = 13) ∧
    (P r = 1 → S r = 0 ∨ S r = 10) ∧
    (P r = 6 → S r = 2 ∨ S r = 3 ∨ S r = 12 ∨ S r = 13) ∧
    (P r = 4 → S r = 1 ∨ S r = 2 ∨ S r = 11 ∨ S r = 12) ∧
    (P r = 8 → S r = 3 ∨ S r = 4 ∨ S r = 13 ∨ S r = 14) := by
  rcases h with ⟨hL, hN, hB, hI, hCases⟩
  rcases hCases with hLow | hNine | hHigh
  · rcases hLow with ⟨hS, hn, hb, he⟩
    omega
  · rcases hNine with ⟨hS, h01 | h10 | h11⟩
    · rcases h01 with ⟨hl, hi, hn, hb, hp⟩
      omega
    · rcases h10 with ⟨hl, hi, hn, hb, hp⟩
      omega
    · rcases h11 with ⟨hl, hi, hn, hb, hp⟩
      omega
  · rcases hHigh with ⟨hS0, hS1, hn, hb, he⟩
    omega

theorem zero_back_predecessor
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hr3 : 3 ≤ r) (hrm : r < m)
    (hBack : backCarry P K r = 0) :
    backCarry P K (r - 1) = 0 ∧ Q (r - 1) = 2 * P (r - 1) := by
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have hs := hFirst.before (r - 1) (by omega)
  have hp := (folded_carry_transition P K (r - 1) (by omega)
    hRows.p_admissible.2.2.2.1).2
  have ix : K - 1 - (r - 1) = K - r := by omega
  rw [ix] at hp
  have hB : backCarry P K (r - 1) = 0 := by
    change carry P (K - (r - 1)) = 0
    change carry P (K - r) = 0 at hBack
    omega
  have he := next_column_no_overflow P K (r - 1) (by omega)
    hRows.p_admissible.2.2.2.1 hRows.p_nongrowth
  rw [hRows.pw_columns (r - 1) (by omega),
    hFirst.low_carries (r - 1) (by omega),
    hFirst.low_carries (r - 1 + 1) (by omega)] at he
  have he' : Q (r - 1) + 10 * backCarry P K (r - 1) =
      2 * P (r - 1) + backCarry P K r := by
    simpa only [backCarry, ix, Nat.zero_add, Nat.add_zero] using he
  exact ⟨hB, by omega⟩

private theorem forward_zero_segment (S : Nat → Nat) (a n : Nat)
    (hStart : carry S a = 0) (hSmall : ∀ i, a ≤ i → i < a + n → S i ≤ 9) :
    carry S (a + n) = 0 := by
  revert hSmall
  induction n with
  | zero =>
      intro _hSmall
      simpa only [Nat.add_zero] using hStart
  | succ n ih =>
      intro hSmall
      have hPrev := ih (by intro i hai hin; apply hSmall i hai; omega)
      have hS := hSmall (a + n) (by omega) (by omega)
      have he := column_equation S (a + n)
      have hout := output_bounded S (a + n)
      have hi : a + Nat.succ n = a + n + 1 := by omega
      rw [hi]
      omega

/-- A previous P-nine followed by a positive low P image needs a
source-high after the proved reset. This is a history requirement, not
a rejection of the displayed S12/P4 exit. -/
theorem nine_predecessor_low_image_requires_source_high
    (S P : Nat → Nat) (K r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0) (hr5 : 5 ≤ r) (hrK : r < K)
    (hPrevious : P (r - 1) = 9) (hPositive : 1 ≤ P r)
    (hSmall : P r ≤ 8) :
    ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i := by
  classical
  by_cases hFound : ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i
  · exact hFound
  · have hSourceSmall : ∀ i, 4 ≤ i → i ≤ r → S i ≤ 9 := by
      intro i hi4 hir
      by_cases hLow : S i ≤ 9
      · exact hLow
      · exact False.elim (hFound ⟨i, hi4, hir, by omega⟩)
    have hCarry : ∀ i, 4 ≤ i → i ≤ r + 1 → carry S i = 0 := by
      intro i hi4 hir
      have he : 4 + (i - 4) = i := by omega
      have hz := forward_zero_segment S 4 (i - 4) hReset (by
        intro v hv4 hvi
        apply hSourceSmall v hv4
        omega)
      rw [he] at hz
      exact hz
    have hAt := nongrowing_low_image_ports S P K r hS hNG hrK
      (hSP r hrK) (by omega)
    have hMatched := matched_source_image S P K r hAt hPositive hSmall
    have hLow := hCarry r (by omega) (by omega)
    have hNext := hCarry (r + 1) (by omega) (by omega)
    have hMatch := hMatched.1
    have hBack : backCarry S K r = 0 := by omega
    have hOld := nongrowing_low_image_ports S P K (r - 1) hS hNG
      (by omega) (hSP (r - 1) (by omega)) (by omega)
    have hOldLow := hCarry (r - 1) (by omega) (by omega)
    have hIndex : r - 1 + 1 = r := by omega
    rcases hOld with ⟨_hoL, _hoN, _hoB, _hoI, hOldCases⟩
    rw [hIndex] at hOldCases
    rcases hOldCases with hOldSmall | hOldNine | hOldHigh
    · rcases hOldSmall with ⟨_hOld4, _hOldNext, _hOldBack, hEq⟩
      omega
    · rcases hOldNine with ⟨_hS9, h01 | h10 | h11⟩
      · rcases h01 with ⟨hl, hi, hn, hb, hp⟩
        omega
      · rcases h10 with ⟨hl, hi, hn, hb, hp⟩
        omega
      · rcases h11 with ⟨hl, hi, hn, hb, hp⟩
        omega
    · have hn1 := hOldHigh.2.2.1
      omega

theorem families_previous (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y) :
    s.previousQ = 0 ∨ s.previousQ = 4 ∨ s.previousQ = 18 := by
  rcases h.2 with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl h0.1
  · exact Or.inl h1.1
  · exact Or.inr (Or.inl h2.1)
  · exact Or.inr (Or.inl h3.1)
  · exact Or.inr (Or.inr h4.1)
  · exact Or.inr (Or.inr h5.1)

theorem families_large_z (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y) (hLarge : 16 ≤ z) :
    s.previousQ = 18 ∧ s.zLow = 0 ∧ s.zBack = 1 := by
  rcases h.2 with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h1 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h2 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h3 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h4 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega
  · rcases h5 with ⟨hPrev, hQL, hQB, hZL, hZB, htQL, htZL, hQZ, hz0, hz1, hYZ⟩
    omega

/-- Earliest-high minimality excludes a Z16/17 exit at columns3 and4.
The column4 exclusion uses the actual Z3 low/reflected 1/0 ports. -/
theorem first_exit_large_z_after_four
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hExit : FirstYHighAfter Y (K + 1) 3 r) (hrm : r < m)
    (hFamily : HighExitFamilies (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r))
    (hLarge : 16 ≤ Z r) : 5 ≤ r := by
  have hShape := families_large_z _ _ _ _ _ _ hFamily hLarge
  have hQPrevious : Q (r - 1) = 18 := hShape.1
  have hZLow : carry Z r = 0 := hShape.2.1
  have hZBack : backCarry Z (K + 1) r = 1 := hShape.2.2
  have hr3 := hExit.start
  by_cases hr5 : 5 ≤ r
  · exact hr5
  · have hCases : r = 3 ∨ r = 4 := by omega
    rcases hCases with hr | hr
    · have hInitialQ := hInitial.previousQ
      rw [hr] at hQPrevious
      omega
    · have hY3 : Y 3 = 9 := hExit.before 3 (by omega) (by omega)
      have hC := pre_high_column P Q Z Y A K m 3 hRows hFirst
        (by omega) (by omega)
      rcases hC with ⟨_hp, _hl0, _hl1, _hpq, _hqz, hzy, _hya⟩
      have hZL3 := hInitial.z_low
      have hZB3 : backCarry Z (K + 1) 3 = 0 := hInitial.z_back
      rw [hr] at hZLow hZBack
      simp only [Nat.reduceAdd] at hzy
      omega

theorem y14_even_rows (p q z previousQ : Nat)
    (h : Y14CoefficientRows p q z previousQ) (hEven : q % 2 = 0) :
    (p = 3 ∧ q = 6 ∧ z = 6 ∧ previousQ = 0) ∨
      (p = 6 ∧ q = 12 ∧ z = 7 ∧ previousQ = 4) ∨
      (p = 4 ∧ q = 8 ∧ z = 17 ∧ previousQ = 18) := by
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨hp, hq, hz, hPrev⟩
    omega
  · rcases h1 with ⟨hp, hq, hz, hPrev⟩
    omega
  · rcases h2 with ⟨hp, hq, hz, hPrev⟩
    omega
  · rcases h3 with ⟨hp, hq, hz, hPrev⟩
    omega
  · rcases h4 with ⟨hp, hq, hz, hPrev⟩
    omega
  · rcases h5 with ⟨hp, hq, hz, hPrev⟩
    omega

/-- All positions, rows, source alternatives and remaining equality
branches are retained in one SAME-tuple conclusion. -/
def ClassifiedExit (S P Q Z Y A : Nat → Nat) (K m j r : Nat) : Prop :=
  r ≤ j ∧ r < m ∧ FirstYHighAfter Y (K + 1) 3 r ∧
  PreHighColumn P Q Z Y A K r ∧
  UpperEdge (samePrefixCut P Q Z Y K r)
    (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r) ∧
  HighExitFamilies (samePrefixCut P Q Z Y K r)
    (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r) ∧
  LowImagePorts S P K r ∧
  carry S (r + 1) = backCarry S K r ∧
  (S r ≤ 4 ∨ (10 ≤ S r ∧ S r ≤ 14)) ∧
  ((Q (r - 1) = 0 ∧ P (r - 1) = 0) ∨
    (Q (r - 1) = 4 ∧ P (r - 1) = 2) ∨
    (Q (r - 1) = 18 ∧ P (r - 1) = 9)) ∧
  (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
  (r = j →
    (Y j = 12 ∧ (A j = 4 ∨ A j = 5)) ∨
    (Y j = 13 ∧ (A j = 6 ∨ A j = 7)) ∨
    (Y j = 14 ∧ A j = 8 ∧ backCarry Y (K + 1) (j + 1) = 0)) ∧
  (Y r = 14 → Y14CoefficientRows (P r) (Q r) (Z r) (Q (r - 1))) ∧
  (r + 2 < j →
    (P r = 3 ∧ Q r = 6 ∧ Z r = 6 ∧ Q (r - 1) = 0) ∨
    (P r = 6 ∧ Q r = 12 ∧ Z r = 7 ∧ Q (r - 1) = 4) ∨
    (P r = 4 ∧ Q r = 8 ∧ Z r = 17 ∧ Q (r - 1) = 18)) ∧
  (16 ≤ Z r → ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i)

/-- The only added lower departure input is the literal 4<=A j field
already present in RetainedDepartureAt. Source reset is the existing
first-reset conclusion, not a new assumption on the original29 caller. -/
theorem first_y_high_source_classification
    (S P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hS : Admissible K S) (hSNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hj : 3 ≤ j) (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8) (hBad : j < m) :
    ∃ r, ClassifiedExit S P Q Z Y A K m j r := by
  obtain ⟨r, hrj, hrm, hExit, hColumn, hPre, _hAt⟩ :=
    earliest_y_exit_before_departure P Q Z Y A K m j
      hRows hFirst hInitial hj hBand hAjUpper hBad
  have hA : 4 ≤ A r ∧ A r ≤ 9 := by
    by_cases hr : r < j
    · have hNine := hBand r hExit.start hr
      omega
    · have heq : r = j := by omega
      rw [heq]
      omega
  have hYA := first_exit_YA_balance P Q Z Y A K 3 r hRows hExit
  have hInner := hExit.inner_back
  have hYLower : 12 ≤ Y r := by omega
  have hYUpper : Y r ≤ 14 := by omega
  have hCut := bad_order_genuine_cut P Q Z Y A K m r hRows hFirst hInitial
    (by intro i hi hir; exact hBand i hi (by omega)) hExit.start hrm
  have hEdge := same_upper_edge P Q Z Y A K m r hRows hFirst hExit.start hrm
  have hYPorts := hExit.cuts r hExit.start (by omega)
  have hSafe := actual_next_safe P Q Z Y A K (r + 1) hRows
    (by omega) (by have hmK := hFirst.valid; omega)
  have hFamily := upper_high_exit_families
    (samePrefixCut P Q Z Y K r) (samePrefixCut P Q Z Y K (r + 1))
    (P r) (Q r) (Z r) (Y r) hEdge hCut.prefix_certificate
    hYPorts.1 hYPorts.2 hYLower hYUpper hSafe
  rcases hFamily.1 with ⟨hPPositive, hPSmall, _hYL, _hYU,
    hPBack, _hYLow, _hYBack, _hYNext, _hPQ⟩
  have hSource := (pre_minimum_source_image S P Q Z Y A K m r
    hS hSNG hSP hRows hFirst hrm).1
  have hSourceMatched := matched_source_image S P K r hSource hPPositive hPSmall
  have hSourceRange : S r ≤ 4 ∨ (10 ≤ S r ∧ S r ≤ 14) := by
    rcases hSourceMatched.2 with hLow | hHigh
    · exact Or.inl hLow.1
    · exact Or.inr ⟨hHigh.1, hHigh.2.1⟩
  have hPrevious := zero_back_predecessor P Q Z Y A K m r
    hRows hFirst hExit.start hrm hPBack
  have hPreviousValues :
      (Q (r - 1) = 0 ∧ P (r - 1) = 0) ∨
      (Q (r - 1) = 4 ∧ P (r - 1) = 2) ∨
      (Q (r - 1) = 18 ∧ P (r - 1) = 9) := by
    have hCases := families_previous _ _ _ _ _ _ hFamily
    have he := hPrevious.2
    rcases hCases with h0 | h4 | h18
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr (Or.inl ⟨h4, by omega⟩)
    · exact Or.inr (Or.inr ⟨h18, by omega⟩)
  have hFourteen : Y r = 14 →
      Y14CoefficientRows (P r) (Q r) (Z r) (Q (r - 1)) := by
    intro hY14
    exact families_at_fourteen _ _ _ _ _ hEdge.2.1 (by
      simpa only [hY14] using hFamily)
  refine ⟨r, hrj, hrm, hExit, hColumn, hEdge, hFamily, hSource,
    hSourceMatched.1, hSourceRange, hPreviousValues, hPre, ?_, hFourteen, ?_, ?_⟩
  · intro heq
    rw [heq] at hYA hInner hYLower hYUpper
    omega
  · intro hFar
    have hY14 := (hPre (by omega)).1
    have hOriginalCut := bad_order_genuine_cut P Q Z Y A K m j
      hRows hFirst hInitial hBand hj hBad
    exact y14_even_rows _ _ _ _ (hFourteen hY14)
      (hOriginalCut.earlier_even r hExit.start hFar)
  · intro hZLarge
    have hr5 := first_exit_large_z_after_four P Q Z Y A K m r
      hRows hFirst hInitial hExit hrm hFamily hZLarge
    have hZShape := families_large_z _ _ _ _ _ _ hFamily hZLarge
    have hQ18 : Q (r - 1) = 18 := hZShape.1
    have hP9 : P (r - 1) = 9 := by have he := hPrevious.2; omega
    exact nine_predecessor_low_image_requires_source_high S P K r hS hSNG hSP
      hReset hr5 (Nat.lt_trans hrm hFirst.valid) hP9 hPPositive hPSmall

#print axioms UpperEdge
#print axioms same_upper_edge
#print axioms Y01Shape
#print axioms invariant_y01_shape
#print axioms HighExitFamilies
#print axioms upper_high_exit_families
#print axioms Y14CoefficientRows
#print axioms families_at_fourteen
#print axioms matched_source_image
#print axioms y14_source_values
#print axioms zero_back_predecessor
#print axioms nine_predecessor_low_image_requires_source_high
#print axioms families_previous
#print axioms families_large_z
#print axioms first_exit_large_z_after_four
#print axioms y14_even_rows
#print axioms ClassifiedExit
#print axioms first_y_high_source_classification

end Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
