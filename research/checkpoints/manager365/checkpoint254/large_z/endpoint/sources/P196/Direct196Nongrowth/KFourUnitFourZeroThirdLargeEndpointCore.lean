import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore
import P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore

/-!
The remaining SAME large-Z endpoint r=j.
Current rows and source ports are finite necessary alternatives.
Next-row refinements are guarded by j+1<m; m=j+1 stays explicit.
Existing retained coupled predicates are used with their full correlations.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

set_option autoImplicit false
set_option Elab.async false

/-- Ten correlated upper endpoint rows. The complete UpperEdge
retains every bounded port and true recurrence, including free bits. -/
def EndpointUpperRows (s t : PrefixCut) (p q z y a : Nat) : Prop :=
  UpperEdge s t p q z y ∧
  s.previousQ = 18 ∧ s.pBack = 0 ∧ s.qLow = 1 ∧
  s.zLow = 0 ∧ s.zBack = 1 ∧ s.yLow = 0 ∧ s.yBack = 1 ∧
  t.zLow = 1 ∧ t.yLow = 1 ∧
  ((p = 3 ∧ q = 7 ∧ z = 16 ∧ s.qBack = 0 ∧ t.qLow = 0 ∧ t.pBack = 1) ∨
    (p = 8 ∧ q = 16 ∧ z = 16 ∧ s.qBack = 1 ∧ t.qLow = 1 ∧ t.pBack = 0) ∨
    (p = 4 ∧ q = 8 ∧ z = 17 ∧ s.qBack = 0 ∧ t.qLow = 0 ∧ t.pBack = 0) ∨
    (p = 8 ∧ q = 17 ∧ z = 17 ∧ s.qBack = 1 ∧ t.qLow = 1 ∧ t.pBack = 1)) ∧
  ((z = 16 ∧ y = 12 ∧ t.zBack = 0 ∧
      ((a = 4 ∧ t.yBack = 0) ∨ (a = 5 ∧ t.yBack = 1))) ∨
    (z = 16 ∧ y = 13 ∧ t.zBack = 1 ∧
      ((a = 6 ∧ t.yBack = 0) ∨ (a = 7 ∧ t.yBack = 1))) ∨
    (z = 17 ∧ y = 14 ∧ a = 8 ∧ t.zBack = 0 ∧ t.yBack = 0))

/-- All source values and both true source orientations remain correlated.
The P3 alternatives retain the complementary low/inner bits. -/
def EndpointSourceRows (S P : Nat → Nat) (K i : Nat) : Prop :=
  LowImagePorts S P K i ∧
  ((P i = 3 ∧
      ((S i = 1 ∧ carry S (i + 1) = 0 ∧ backCarry S K i = 0 ∧
          carry S i + backCarry S K (i + 1) = 1) ∨
        (S i = 11 ∧ carry S (i + 1) = 1 ∧ backCarry S K i = 1 ∧
          carry S i + backCarry S K (i + 1) = 1))) ∨
    (P i = 4 ∧
      ((S i = 1 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 2 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 11 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1) ∨
        (S i = 12 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1))) ∨
    (P i = 8 ∧
      ((S i = 3 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 4 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 13 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1) ∨
        (S i = 14 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1))))

/-- The eight exact emitted rows after the retained E!=6 exclusion. -/
def EndpointEmissionRows (a b g e beta : Nat) : Prop :=
  (a = 4 ∧ b = 14 ∧ g = 9 ∧ e = 0 ∧ beta = 1) ∨
  (a = 5 ∧ b = 15 ∧ g = 10 ∧ e = 1 ∧ beta = 0) ∨
  (a = 5 ∧ b = 15 ∧ g = 11 ∧ e = 2 ∧ beta = 1) ∨
  (a = 6 ∧ b = 16 ∧ g = 12 ∧ e = 3 ∧ beta = 0) ∨
  (a = 6 ∧ b = 16 ∧ g = 13 ∧ e = 4 ∧ beta = 1) ∨
  (a = 7 ∧ b = 17 ∧ g = 14 ∧ e = 5 ∧ beta = 0) ∨
  (a = 8 ∧ b = 18 ∧ g = 16 ∧ e = 7 ∧ beta = 0) ∨
  (a = 8 ∧ b = 18 ∧ g = 17 ∧ e = 8 ∧ beta = 1)

/-- A projection of the literal retained departure, not new physical
premises on the original29 caller. Every existing coupled predicate
is retained in full rather than reduced to a coefficient summary. -/
def EndpointRetainedNext (A B G E : Nat → Nat) (V U i : Nat) : Prop :=
  RetainedDeparture A B G E V U i ∧ E i ≠ 6 ∧
  (E i = 0 → ZeroNext A B G E V U i ∧ E (i + 1) = 0) ∧
  (E i = 1 → OneFollowing A B G E V U i) ∧
  (E i = 2 → TwoFollowing A B G E V U i) ∧
  (E i = 3 → ThreeFollowing A B G E V U i) ∧
  (E i = 4 → FourLowerNext A B G E V U i)

def EndpointFrame (S P Q Z Y A B G E : Nat → Nat)
    (K V U i : Nat) : Prop :=
  EndpointUpperRows (samePrefixCut P Q Z Y K i)
    (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) (A i) ∧
  EndpointSourceRows S P K i ∧
  EndpointEmissionRows (A i) (B i) (G i) (E i) (backCarry B U (i + 1)) ∧
  EndpointRetainedNext A B G E V U i

/-- Current-row classification only; no assumption on the next minimum
cell is used, so the equality m=i+1 remains in this frame. -/
theorem large_endpoint_upper_rows
    (s t : PrefixCut) (p q z y a : Nat)
    (hEdge : UpperEdge s t p q z y)
    (hFamily : HighExitFamilies s t p q z y)
    (ha4 : 4 ≤ a) (ha8 : a ≤ 8)
    (hYA : a + 10 * (t.yLow + s.yBack) = 2 * y + s.yLow + t.yBack)
    (hLarge : 16 ≤ z) :
    EndpointUpperRows s t p q z y a := by
  have hOriginal := hEdge
  rcases hEdge with ⟨_bs, bt, _hp, _hq, _hz, _hy, _previous,
    _pb, _ql, _qb, _zl, _zb, _yl, _yb, _pq, _qz, _zy⟩
  rcases bt with ⟨_prevB, pbB, _qlB, _qbB, _zlB, zbB, _ylB, ybB⟩
  rcases hFamily with ⟨hCommon, hCases⟩
  rcases hCommon with ⟨hp1, hp8, hy12, hy14, hpBack, hyLow, hyBack,
    hyNext, hPQ⟩
  unfold EndpointUpperRows
  refine ⟨hOriginal, ?_⟩
  rcases hCases with h | h | h | h | h | h
  all_goals
    rcases h with ⟨hPrevious, hQL, hQB, hZL, hZB, hNextQL, hNextZL,
      hQZ, hz0, hz1, hYZ⟩
    omega

theorem large_endpoint_source_rows (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i) (hP : P i = 3 ∨ P i = 4 ∨ P i = 8) :
    EndpointSourceRows S P K i := by
  have hOriginal := h
  rcases h with ⟨hL, hN, hB, hI, hCases⟩
  unfold EndpointSourceRows
  refine ⟨hOriginal, ?_⟩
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

theorem endpoint_emission_rows (A B G E : Nat → Nat) (V U i : Nat)
    (hD : RetainedDeparture A B G E V U i) (hNoSix : E i ≠ 6) :
    EndpointEmissionRows (A i) (B i) (G i) (E i) (backCarry B U (i + 1)) := by
  have ha4 := hD.incoming_lower
  have ha8 := hD.incoming_upper
  have hb := hD.source_value
  have he := hD.emitted_balance
  have hg := hD.exit.middle_balance
  have hbit := hD.exit.source_next_back_bound
  unfold EndpointEmissionRows
  omega

theorem large_endpoint_rows
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) :
    EndpointFrame S P Q Z Y A B G E K V U j := by
  have hD := hRetained.1
  rcases hClass with ⟨_rj, _rm, _exit, hColumn, hEdge, hFamily,
    hSource, _matched, _range, _previous, _pre, _at, _fourteen, _far, _high⟩
  rcases hColumn with ⟨_p, _pl, _pn, _pq, _qz, _zy, hYA⟩
  have hUpper := large_endpoint_upper_rows _ _ _ _ _ _ _
    hEdge hFamily hD.incoming_lower hD.incoming_upper hYA hLarge
  have hP : P j = 3 ∨ P j = 4 ∨ P j = 8 := by
    rcases hUpper with ⟨_edge, _prev, _pb, _ql, _zl, _zb, _yl, _yb,
      _nextZ, _nextY, hPQ, _hYA⟩
    rcases hPQ with h | h | h | h
    all_goals have hp := h.1; omega
  exact ⟨hUpper, large_endpoint_source_rows S P K j hSource hP,
    endpoint_emission_rows A B G E V U j hD hRetained.2.1, hRetained⟩

/-- The successor restriction uses another actual UpperEdge.
In particular the odd-Q deduction uses the reflected P recurrence;
no independent oddness hypothesis is substituted for it. -/
theorem large_endpoint_next_scalar
    (s t u : PrefixCut) (p q z y a pn qn zn yn an : Nat)
    (hUpper : EndpointUpperRows s t p q z y a)
    (hNext : UpperEdge t u pn qn zn yn)
    (hYA : an + 10 * (u.yLow + t.yBack) = 2 * yn + t.yLow + u.yBack) :
    (q % 2 = 1 → p = 3 ∧ q = 7 ∧ z = 16 ∧ y = 13 ∧ a = 7) ∧
    (y = 12 → an = 0 ∨ (7 ≤ an ∧ an ≤ 18)) ∧
    (t.yBack = 0 → an ≠ 0) ∧
    (a = 4 → yn = 9 ∧ an = 9) ∧
    (a = 8 → yn = 9 ∧ an = 9) ∧
    (a = 6 →
      (an = 6 → zn = 10 ∧ yn = 2) ∧
      (an = 15 → zn = 13 ∧ yn = 7)) := by
  rcases hUpper with ⟨hCurrent, hPrev18, hPB0, hQL1, hZL0, hZB1,
    hYL0, hYB1, hNextZ1, hNextY1, hPQ, hYAcases⟩
  have hFlat : 12 ≤ y ∧ y ≤ 14 ∧ 4 ≤ a ∧ a ≤ 8 ∧
      a + 20 = 2 * y + t.yBack ∧ y + 20 = 2 * z + t.zBack := by
    rcases hYAcases with h12 | h13 | h14
    · rcases h12 with ⟨hz, hy, hzb, hA⟩
      rcases hA with ⟨ha, hyb⟩ | ⟨ha, hyb⟩ <;> omega
    · rcases h13 with ⟨hz, hy, hzb, hA⟩
      rcases hA with ⟨ha, hyb⟩ | ⟨ha, hyb⟩ <;> omega
    · rcases h14 with ⟨hz, hy, ha, hzb, hyb⟩
      omega
  rcases hFlat with ⟨hy12, hy14, ha4, ha8, hYAcurrent, hZYcurrent⟩
  rcases hCurrent with ⟨bs, bt, _hp, _hq, _hz, _hy, hPrevious,
    _hpBack, _hQL, _hQB, _hZL, _hZB, _hYL, _hYB, _hPQ, _hQZ, _hZY⟩
  rcases hNext with ⟨_bt', bu, hpn, hqn, hzn, hyn, _nextPrevious,
    hPBack, hQL, hQB, hZL, hZB, hYL, hYB, hPQnext, hQZ, hZY⟩
  rcases bs with ⟨_sprev, _spb, _sql, _sqb, _szl, _szb, _syl, _syb⟩
  rcases bt with ⟨_tprev, tpb, tql, tqb, tzl, tzb, tyl, tyb⟩
  rcases bu with ⟨_uprev, upb, uql, uqb, uzl, uzb, uyl, uyb⟩
  rcases hPQ with h | h | h | h
  all_goals
    rcases h with ⟨hp, hq, hz, hqb, hql, hpb⟩
    omega

/-- Additional next-row information only in the strict j+1<m range.
The full old coupled outcomes remain conjuncts. No post-departure
A-nine band or source-carry zero band is assumed. -/
def EndpointNextRows (P Q Z Y A B G E : Nat → Nat) (K V U i : Nat) : Prop :=
  UpperEdge (samePrefixCut P Q Z Y K (i + 1))
    (samePrefixCut P Q Z Y K (i + 1 + 1))
    (P (i + 1)) (Q (i + 1)) (Z (i + 1)) (Y (i + 1)) ∧
  PreHighColumn P Q Z Y A K (i + 1) ∧
  (Q i % 2 = 1 →
    P i = 3 ∧ Q i = 7 ∧ Z i = 16 ∧ Y i = 13 ∧ A i = 7 ∧ E i = 5) ∧
  (A i = 4 →
    Y (i + 1) = 9 ∧ A (i + 1) = 9 ∧
    ZeroNext A B G E V U i ∧ E (i + 1) = 0 ∧
    ReverseNineCut A B G V U (i + 1 + 1)) ∧
  (E i = 1 →
    OneFollowing A B G E V U i ∧
    ((B (i + 1) = 5 ∧ A (i + 1) = 0) ∨
      (B (i + 1) = 9 ∧ A (i + 1) = 13 ∧
        carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1))) ∧
  (E i = 2 →
    TwoFollowing A B G E V U i ∧
    (B (i + 1) = 10 →
      A (i + 1) = 14 ∧ carry A (i + 1 + 1) = 1 ∧
        backCarry A V (i + 1) = 1)) ∧
  (E i = 3 →
    ThreeFollowing A B G E V U i ∧ 7 ≤ B (i + 1)) ∧
  (E i = 4 →
    FourLowerNext A B G E V U i ∧
    ((Z (i + 1) = 10 ∧ Y (i + 1) = 2 ∧ A (i + 1) = 6) ∨
      (Z (i + 1) = 13 ∧ Y (i + 1) = 7 ∧ A (i + 1) = 15))) ∧
  (A i = 8 → Y (i + 1) = 9 ∧ A (i + 1) = 9)

theorem large_endpoint_next_before_high
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hGap : j + 1 < m) :
    EndpointNextRows P Q Z Y A B G E K V U j := by
  have hFrame := large_endpoint_rows S P Q Z Y A B G E K m V U j
    hClass hRetained hLarge
  have hUpper := hFrame.1
  have hStart := hClass.2.2.1.start
  have hNext := same_upper_edge P Q Z Y A K m (j + 1)
    hRows hFirst (by omega) hGap
  have hColumn := pre_high_column P Q Z Y A K m (j + 1)
    hRows hFirst (by omega) hGap
  have hYA := hColumn.2.2.2.2.2.2
  have hScalar := large_endpoint_next_scalar
    (samePrefixCut P Q Z Y K j)
    (samePrefixCut P Q Z Y K (j + 1))
    (samePrefixCut P Q Z Y K (j + 1 + 1))
    (P j) (Q j) (Z j) (Y j) (A j)
    (P (j + 1)) (Q (j + 1)) (Z (j + 1)) (Y (j + 1)) (A (j + 1))
    hUpper hNext hYA
  rcases hScalar with ⟨hOdd, hTwelve, hNoZero, hFourA, hEightA, hSixA⟩
  have hCurrentYA : A j + 20 = 2 * Y j + backCarry Y (K + 1) (j + 1) := by
    have hFirstY := hClass.2.2.1
    have hLow := (hFirstY.cuts j hFirstY.start (by omega)).1
    have hBack := (hFirstY.cuts j hFirstY.start (by omega)).2
    have hNextLow := hFirstY.next_low
    have he := hClass.2.2.2.1.2.2.2.2.2.2
    rw [hLow, hBack, hNextLow] at he
    omega
  have hYRange : 12 ≤ Y j ∧ Y j ≤ 14 := by
    have hF := hClass.2.2.2.2.2.1.1
    exact ⟨hF.2.2.1, hF.2.2.2.1⟩
  have hYBit : backCarry Y (K + 1) (j + 1) ≤ 1 :=
    hClass.2.2.1.inner_back
  rcases hRetained with ⟨hD, hNotSix, hZero, hOne, hTwo, hThree, hFour⟩
  have hEmit := hD.emitted_balance
  have hEmitBit := hD.exit.source_next_back_bound
  refine ⟨hNext, hColumn, ?_, ?_, ?_, ?_, ?_, ?_, hEightA⟩
  · intro hq
    obtain ⟨hp, hQ, hz, hy, ha⟩ := hOdd hq
    exact ⟨hp, hQ, hz, hy, ha, by omega⟩
  · intro ha
    have he : E j = 0 := by omega
    obtain ⟨hZ, hEn⟩ := hZero he
    have hUpperNext := hFourA ha
    exact ⟨hUpperNext.1, hUpperNext.2, hZ, hEn, hZ.reverse_entry hEn⟩
  · intro he
    have hn := hOne he
    have ha := hn.incoming_current
    have hy12 : Y j = 12 := by omega
    have hNextRange := hTwelve hy12
    refine ⟨hn, ?_⟩
    rcases hn.cases with h5 | h9
    · rcases h5 with ⟨hb, _bb, _g, _gb, _bl, _gl, _e, han, _al, _ab⟩
      exact Or.inl ⟨hb, han⟩
    · rcases h9 with ⟨hb, _bb, _g, _bl, _gl, _e, _gb, hAllocation⟩
      rcases hAllocation with ⟨han, _al, _ab⟩ | ⟨han, hal, hab⟩
      · omega
      · exact Or.inr ⟨hb, han, hal, hab⟩
  · intro he
    have hn := hTwo he
    have ha := hn.incoming_current
    have hy12 : Y j = 12 := by omega
    have hNextRange := hTwelve hy12
    refine ⟨hn, ?_⟩
    intro hb
    rcases hn.incoming_ten hb with ⟨han, _al, _ab⟩ | ⟨han, hal, hab⟩
    · omega
    · exact ⟨han, hal, hab⟩
  · intro he
    have hn := hThree he
    have ha := hn.incoming_current
    have hBack : backCarry Y (K + 1) (j + 1) = 0 := by omega
    have hNot := hNoZero hBack
    have hb6 := hn.source_lower
    refine ⟨hn, ?_⟩
    by_cases hb : B (j + 1) = 6
    · have hz := (hn.incoming_six hb).1
      exact False.elim (hNot hz)
    · omega
  · intro he
    have hn := hFour he
    have hNextCases := hSixA hn.incoming_current
    refine ⟨hn, ?_⟩
    rcases hn.incoming_cases with ⟨ha, _al, _ab⟩ | ⟨ha, _al, _ab⟩
    · obtain ⟨hz, hy⟩ := hNextCases.1 ha
      exact Or.inl ⟨hz, hy, ha⟩
    · obtain ⟨hz, hy⟩ := hNextCases.2 ha
      exact Or.inr ⟨hz, hy, ha⟩

/-- The next column is either the SAME first P-high, or the only
remaining odd endpoint is the complete P3/Q7/Z16/Y13/A7/E5 row. -/
theorem large_endpoint_odd_or_first_high
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hOdd : Q j % 2 = 1) :
    m = j + 1 ∨
      (P j = 3 ∧ Q j = 7 ∧ Z j = 16 ∧ Y j = 13 ∧ A j = 7 ∧ E j = 5) := by
  by_cases hGap : j + 1 < m
  · have hn := large_endpoint_next_before_high S P Q Z Y A B G E
      K m V U j hRows hFirst hClass hRetained hLarge hGap
    exact Or.inr (hn.2.2.1 hOdd)
  · have hjm := hClass.2.1
    exact Or.inl (by omega)

#print axioms EndpointUpperRows
#print axioms EndpointSourceRows
#print axioms EndpointEmissionRows
#print axioms EndpointRetainedNext
#print axioms EndpointFrame
#print axioms large_endpoint_upper_rows
#print axioms large_endpoint_source_rows
#print axioms endpoint_emission_rows
#print axioms large_endpoint_rows
#print axioms large_endpoint_next_scalar
#print axioms EndpointNextRows
#print axioms large_endpoint_next_before_high
#print axioms large_endpoint_odd_or_first_high

end Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore
