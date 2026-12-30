import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

/-!
A finite-width splice obstruction at the SAME first Y-high.
All upper-edge ports are instantiated by actual carries at widths K and K+1.
The retained A-nine band and original departure range reject a large-Z exit
strictly before j. Periodic interiors before j and small-Z alternatives remain.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

set_option autoImplicit false
set_option Elab.async false

/-- Exact next-row restriction at either retained Z17/Y14 exit.
The delayed Q value is the actual previousQ field of the next cut. -/
theorem seventeen_exit_next_rows
    (s t u : PrefixCut) (p q pn qn zn yn : Nat)
    (hCurrent : UpperEdge s t p q 17 14)
    (hNext : UpperEdge t u pn qn zn yn)
    (hQ : q = 8 ∨ q = 17) :
    t.zLow = 1 ∧ t.zBack = 0 ∧ t.yLow = 1 ∧
      ((zn = 9 ∧ yn = 9 ∧ u.zLow = 1 ∧ u.zBack = 0) ∨
        (7 ≤ zn ∧ zn ≤ 8 ∧ 15 ≤ yn ∧ yn ≤ 18 ∧ u.zLow = 0)) := by
  rcases hCurrent with ⟨bs, bt, _hp, _hq, _hz, _hy, hPrevious,
    _hpBack, hQL, hQB, hZL, hZB, hYL, _hYB,
    _hPQ, _hQZ, hZY⟩
  rcases hNext with ⟨_bt', bu, _hpn, hqn, _hzn, _hyn, _hNextPrevious,
    _hNextPBack, hNextQL, hNextQB, hNextZL, hNextZB,
    _hNextYL, _hNextYB, _hNextPQ, hNextQZ, hNextZY⟩
  rcases bs with ⟨_sprev, _spb, sql, _sqb, szl, _szb, syl, _syb⟩
  rcases bt with ⟨_tprev, _tpb, _tql, tqb, _tzl, tzb, _tyl, _tyb⟩
  rcases bu with ⟨_uprev, _upb, uql, uqb, uzl, uzb, _uyl, _uyb⟩
  have hPorts : t.zLow = 1 ∧ t.zBack = 0 ∧ t.yLow = 1 := by omega
  rcases hPorts with ⟨hzl, hzb, hyl⟩
  refine ⟨hzl, hzb, hyl, ?_⟩
  have hZSmall : zn ≤ 9 := by omega
  have hZLower : 7 ≤ zn := by
    rcases hQ with h8 | h17 <;> omega
  by_cases hNine : zn = 9
  · apply Or.inl
    exact ⟨hNine, by omega, by omega, by omega⟩
  · apply Or.inr
    exact ⟨hZLower, by omega, by omega, by omega, by omega⟩

/-- On the A-nine side of the departure, the successor A is zero
or at least11. Both alternatives are outside the retained interval4..9. -/
theorem seventeen_exit_successor_gap
    (s t u : PrefixCut) (p q pn qn zn yn an : Nat)
    (hCurrent : UpperEdge s t p q 17 14)
    (hNext : UpperEdge t u pn qn zn yn)
    (hQ : q = 8 ∨ q = 17)
    (hBack : t.yBack = 1)
    (hYA : an + 10 * (u.yLow + t.yBack) =
      2 * yn + t.yLow + u.yBack) :
    an = 0 ∨ (11 ≤ an ∧ an ≤ 18) := by
  have hRows := seventeen_exit_next_rows s t u p q pn qn zn yn
    hCurrent hNext hQ
  rcases hRows with ⟨_hzl, _hzb, hyl, hNine | hHigh⟩
  · rcases hNext with ⟨_bt, bu, _hp, _hq, _hz, _hy, _prev,
      _pb, _ql, _qb, _zl, _zb, hNextLow, hNextBack, _pq, _qz, _zy⟩
    have hub := bu.2.2.2.2.2.2.2
    have hy9 := hNine.2.1
    exact Or.inl (by omega)
  · rcases hNext with ⟨_bt, bu, _hp, _hq, _hz, _hy, _prev,
      _pb, _ql, _qb, _zl, _zb, hNextLow, _hNextBack, _pq, _qz, _zy⟩
    have hub := bu.2.2.2.2.2.2.2
    have hyLower := hHigh.2.2.1
    have hyUpper := hHigh.2.2.2.1
    exact Or.inr ⟨by omega, by omega⟩

/-- A large-Z exit cannot precede an additional A-nine row or the
original4..8 departure. The endpoint bounds are explicit premises here,
not premises silently added to the older23-argument return theorem. -/
theorem large_Z_exit_is_departure
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hLargeZ : 16 ≤ Z r) : r = j := by
  rcases hClass with ⟨hrj, hrm, hExit, _hColumn, hEdge, _hFamily,
    _hSource, _hMatched, _hSourceRange, _hPrevious,
    hPre, _hAt, hFourteen, _hFar, _hHigh⟩
  by_cases heq : r = j
  · exact heq
  · have hStrict : r < j := by omega
    have hY := (hPre hStrict).1
    have hBack := (hPre hStrict).2
    have hFamilies := hFourteen hY
    have hAt : Z r = 17 ∧ (Q r = 8 ∨ Q r = 17) := by
      rcases hFamilies with h0 | h1 | h2 | h3 | h4 | h5
      · rcases h0 with ⟨_hp, _hq, hz, _prev⟩
        omega
      · rcases h1 with ⟨_hp, _hq, hz, _prev⟩
        omega
      · rcases h2 with ⟨_hp, _hq, hz, _prev⟩
        omega
      · rcases h3 with ⟨_hp, _hq, hz, _prev⟩
        omega
      · rcases h4 with ⟨_hp, hq, hz, _prev⟩
        exact ⟨hz, Or.inl hq⟩
      · rcases h5 with ⟨_hp, hq, hz, _prev⟩
        exact ⟨hz, Or.inr hq⟩
    have hNext := same_upper_edge P Q Z Y A K m (r + 1)
      hRows hFirst (by have hs := hExit.start; omega) (by omega)
    have hNextColumn := pre_high_column P Q Z Y A K m (r + 1)
      hRows hFirst (by have hs := hExit.start; omega) (by omega)
    rcases hNextColumn with ⟨_hp, _hpl, _hpn, _hpq, _hqz, _hzy, hYA⟩
    rw [hAt.1, hY] at hEdge
    have hGap := seventeen_exit_successor_gap
      (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P r) (Q r) (P (r + 1)) (Q (r + 1)) (Z (r + 1))
      (Y (r + 1)) (A (r + 1)) hEdge hNext hAt.2 hBack hYA
    have hNextRange : 4 ≤ A (r + 1) ∧ A (r + 1) ≤ 9 := by
      by_cases hBefore : r + 1 < j
      · have hn := hBand (r + 1) (by have hs := hExit.start; omega) hBefore
        exact ⟨by omega, by omega⟩
      · have hi : r + 1 = j := by omega
        rw [hi]
        exact ⟨hAjLower, by omega⟩
    rcases hGap with hZero | hHigh
    · omega
    · omega

/-- The original q anchor and whole refinement are retained. -/
theorem large_Z_refinement_at_departure
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hLargeZ : 16 ≤ Z r) :
    ReignitionRefinement S P Q Z Y A K m j r q ∧ r = j := by
  exact ⟨hRe, large_Z_exit_is_departure S P Q Z Y A K m j r
    hRows hFirst hBand hAjLower hAjUpper hBad hRe.1 hLargeZ⟩

/-- A strict earlier exit retains only the already listed small-Z
families. This does not analyze or reject those families. -/
theorem strict_exit_has_small_Z
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hStrict : r < j) : Z r = 6 ∨ Z r = 7 := by
  have hNotLarge : Z r < 16 := by
    by_cases hLarge : 16 ≤ Z r
    · have hEq := large_Z_exit_is_departure S P Q Z Y A K m j r
        hRows hFirst hBand hAjLower hAjUpper hBad hClass hLarge
      omega
    · omega
  rcases hClass with ⟨_hrj, _hrm, _hExit, _hColumn, _hEdge, _hFamily,
    _hSource, _hMatched, _hSourceRange, _hPrevious,
    hPre, _hAt, hFourteen, _hFar, _hHigh⟩
  have hCases := hFourteen (hPre hStrict).1
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl h0.2.2.1
  · exact Or.inl h1.2.2.1
  · exact Or.inr h2.2.2.1
  · exact Or.inr h3.2.2.1
  · have hz := h4.2.2.1
    omega
  · have hz := h5.2.2.1
    omega

#print axioms seventeen_exit_next_rows
#print axioms seventeen_exit_successor_gap
#print axioms large_Z_exit_is_departure
#print axioms large_Z_refinement_at_departure
#print axioms strict_exit_has_small_Z

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore
