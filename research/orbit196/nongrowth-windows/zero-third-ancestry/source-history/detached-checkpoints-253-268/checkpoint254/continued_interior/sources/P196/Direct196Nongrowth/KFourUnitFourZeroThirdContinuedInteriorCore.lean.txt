import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

/-!
The SAME first Y-high strictly inside the retained A-nine band.
Only the already supplied six Y14 coefficient alternatives are split.
No departure endpoint bounds, new caller premise, or state enumeration.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdContinuedInteriorCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

set_option autoImplicit false
set_option Elab.async false

private theorem next_y_of_nine
    (t u : PrefixCut) (pn qn zn yn : Nat)
    (hNext : UpperEdge t u pn qn zn yn)
    (hLow : t.yLow = 1) (hBack : t.yBack = 1)
    (hYA : 9 + 10 * (u.yLow + t.yBack) =
      2 * yn + t.yLow + u.yBack) :
    yn = 14 ∧ u.yBack = 0 := by
  rcases hNext with ⟨_bt, bu, _hp, _hq, _hz, hyn, _prev,
    _pb, _ql, _qb, _zl, _zb, hYL, hYB, _pq, _qz, _zy⟩
  rcases bu with ⟨_uprev, _upb, _uql, _uqb, _uzl, _uzb, uyl, uyb⟩
  omega

private theorem six_has_no_fourteen_successor
    (s t u : PrefixCut) (p q pn qn zn : Nat)
    (hCurrent : UpperEdge s t p q 6 14)
    (hNext : UpperEdge t u pn qn zn 14)
    (hQ : q = 6 ∨ q = 15) : False := by
  rcases hCurrent with ⟨bs, bt, _hp, _hq, _hz, _hy, hPrevious,
    _pb, hQL, _qb, hZL, _zb, _yl, _yb, _pq, _qz, hZY⟩
  rcases hNext with ⟨_bt, bu, _hpn, hqn, hzn, _hyn, _nextPrevious,
    _nextPB, hNextQL, hNextQB, hNextZL, hNextZB, _nextYL, _nextYB,
    _nextPQ, hNextQZ, hNextZY⟩
  rcases bs with ⟨_sprev, _spb, sql, _sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_tprev, _tpb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases bu with ⟨_uprev, _upb, uql, uqb, uzl, uzb, _uyl, _uyb⟩
  have hZPorts : t.zLow = 0 ∧ t.zBack = 1 := by omega
  have hNextZ : zn = 17 := by omega
  rcases hQ with hSix | hFifteen <;> omega

private theorem one_three_seven_has_no_fourteen_successor
    (s t u : PrefixCut) (pn qn zn : Nat)
    (hCurrent : UpperEdge s t 1 3 7 14)
    (hNext : UpperEdge t u pn qn zn 14) : False := by
  rcases hCurrent with ⟨bs, bt, _hp, _hq, _hz, _hy, hPrevious,
    hPB, hQL, _qb, hZL, _zb, _yl, _yb, hPQ, _qz, hZY⟩
  rcases hNext with ⟨_bt, bu, hpn, hqn, hzn, _hyn, _nextPrevious,
    hNextPB, hNextQL, hNextQB, hNextZL, hNextZB, _nextYL, _nextYB,
    hNextPQ, hNextQZ, hNextZY⟩
  rcases bs with ⟨_sprev, spb, sql, _sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_tprev, tpb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases bu with ⟨_uprev, upb, uql, uqb, uzl, uzb, _uyl, _uyb⟩
  have hPNext : t.pBack = 1 ∧ pn = 9 ∧ u.pBack = 1 ∧ qn = 9 := by omega
  have hZPorts : t.zLow = 0 ∧ t.zBack = 0 := by omega
  have hNextZ : zn = 7 := by omega
  omega

/-- A further A-nine column leaves exactly the P6/Q12/Z7 exit.
The guard is strict: neither r+1=j nor r=j is analyzed here. -/
theorem continued_interior_exit_row
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hInterior : r + 1 < j) :
    P r = 6 ∧ Q r = 12 ∧ Z r = 7 ∧ Q (r - 1) = 4 := by
  rcases hClass with ⟨_hrj, _hrm, hExit, _hColumn, hCurrent, _hFamily,
    _hSource, _hMatched, _hSourceRange, _hPrevious,
    hPre, _hAt, hFourteen, _hFar, _hHigh⟩
  have hStrict : r < j := by omega
  have hY := (hPre hStrict).1
  have hBack := (hPre hStrict).2
  have hStart := hExit.start
  have hNext := same_upper_edge P Q Z Y A K m (r + 1)
    hRows hFirst (by omega) (by omega)
  have hNextColumn := pre_high_column P Q Z Y A K m (r + 1)
    hRows hFirst (by omega) (by omega)
  have hYA := hNextColumn.2.2.2.2.2.2
  have hANine := hBand (r + 1) (by omega) hInterior
  rw [hANine] at hYA
  have hNextY := next_y_of_nine
    (samePrefixCut P Q Z Y K (r + 1))
    (samePrefixCut P Q Z Y K (r + 1 + 1))
    (P (r + 1)) (Q (r + 1)) (Z (r + 1)) (Y (r + 1))
    hNext hExit.next_low hBack hYA
  have hNext14 : UpperEdge
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P (r + 1)) (Q (r + 1)) (Z (r + 1)) 14 := by
    simpa only [hNextY.1] using hNext
  have hCases := hFourteen hY
  rw [hY] at hCurrent
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨_hp, hq, hz, _prev⟩
    rw [hz] at hCurrent
    exact False.elim (six_has_no_fourteen_successor
      (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P r) (Q r) (P (r + 1)) (Q (r + 1)) (Z (r + 1))
      hCurrent hNext14 (Or.inl hq))
  · rcases h1 with ⟨_hp, hq, hz, _prev⟩
    rw [hz] at hCurrent
    exact False.elim (six_has_no_fourteen_successor
      (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P r) (Q r) (P (r + 1)) (Q (r + 1)) (Z (r + 1))
      hCurrent hNext14 (Or.inr hq))
  · rcases h2 with ⟨hp, hq, hz, _prev⟩
    rw [hp, hq, hz] at hCurrent
    exact False.elim (one_three_seven_has_no_fourteen_successor
      (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P (r + 1)) (Q (r + 1)) (Z (r + 1))
      hCurrent hNext14)
  · exact h3
  · rcases h4 with ⟨_hp, hq, hz, _prev⟩
    rw [hz] at hCurrent
    have hGap := seventeen_exit_successor_gap
      (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P r) (Q r) (P (r + 1)) (Q (r + 1))
      (Z (r + 1)) (Y (r + 1)) 9
      hCurrent hNext (Or.inl hq) hBack hYA
    rcases hGap with hZero | hHigh <;> omega
  · rcases h5 with ⟨_hp, hq, hz, _prev⟩
    rw [hz] at hCurrent
    have hGap := seventeen_exit_successor_gap
      (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1))
      (samePrefixCut P Q Z Y K (r + 1 + 1))
      (P r) (Q r) (P (r + 1)) (Q (r + 1))
      (Z (r + 1)) (Y (r + 1)) 9
      hCurrent hNext (Or.inr hq) hBack hYA
    rcases hGap with hZero | hHigh <;> omega

#print axioms continued_interior_exit_row

end Direct196Nongrowth.KFourUnitFourZeroThirdContinuedInteriorCore
