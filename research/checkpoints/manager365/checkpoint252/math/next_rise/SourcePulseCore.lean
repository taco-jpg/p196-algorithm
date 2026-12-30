import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

/-!
Bounded first source-carry return before the SAME earliest Y-high.
Only the already selected first-reignition alternatives and actual
S/P/Q/Z/Y edges are used. No new prefix enumeration is performed.
SOURCE_ONLY_UNCOMPILED. A single return is not a renewed zero band.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

set_option autoImplicit false
set_option Elab.async false

private def PulsePhase (s : PrefixCut) (previous low zl zb : Nat) : Prop :=
  s.previousQ = previous ∧ s.qLow = low ∧ s.zLow = zl ∧ s.zBack = zb

/-- Exact ports at a return, without a statement about later carries. -/
theorem source_one_return_ports (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hLow : carry S i = 1) (hNext : carry S (i + 1) = 0) :
    S i ≤ 4 ∧ backCarry S K i = 0 ∧
      P i = 2 * S i + 1 + backCarry S K (i + 1) := by
  rcases h with ⟨_hl, _hn, _hb, _hi, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · rcases hSmall with ⟨hs, _hn, hb, he⟩
    exact ⟨hs, hb, by omega⟩
  · rcases hNine with ⟨_hs, h01 | h10 | h11⟩
    · have hh := h01.1
      omega
    · have hh := h10.2.2.1
      omega
    · have hh := h11.2.2.1
      omega
  · have hh := hHigh.2.2.1
    omega

private theorem active_back_zero (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hl : carry S i = 1) (hn : carry S (i + 1) = 1)
    (hb : backCarry S K i = 0) :
    S i = 9 ∧ P i = 9 ∧ backCarry S K (i + 1) = 0 := by
  rcases h with ⟨_hl, _hn, _hb, _hi, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · have hh := hSmall.2.1
    omega
  · rcases hNine with ⟨hs, h01 | h10 | h11⟩
    · have hh := h01.1
      omega
    · exact ⟨hs, h10.2.2.2.2, h10.2.1⟩
    · have hh := h11.2.2.2.1
      omega
  · have hh := hHigh.2.2.2.1
    omega

private theorem active_image_zero (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i) (hl : carry S i = 1)
    (hp : P i = 0) : backCarry S K (i + 1) = 1 := by
  rcases h with ⟨_hl, _hn, _hb, hi, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · have he := hSmall.2.2.2
    omega
  · rcases hNine with ⟨_hs, h01 | h10 | h11⟩
    · have hh := h01.1
      omega
    · have hh := h10.2.2.2.2
      omega
    · exact h11.2.1
  · rcases hHigh with ⟨hs, _hu, _hn, _hb, he⟩
    omega

private theorem active_image_nine (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i) (hl : carry S i = 1)
    (hb : backCarry S K i = 1) (hp : P i = 9) :
    backCarry S K (i + 1) = 0 := by
  rcases h with ⟨_hl, _hn, _hb, hi, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · have hh := hSmall.2.2.1
    omega
  · rcases hNine with ⟨_hs, h01 | h10 | h11⟩
    · have hh := h01.1
      omega
    · have hh := h10.2.2.2.1
      omega
    · have hh := h11.2.2.2.2
      omega
  · rcases hHigh with ⟨_hs, hu, _hn, _hb, he⟩
    omega

private theorem upper_twice (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0) :
    q = 2 * p := by
  rcases h with ⟨_hs, _ht, _hp, _hq, _hz, _hy, _next, _pb,
    _ql, _qb, _zl, _zb, _yl, _yb, he, _qz, _zy⟩
  omega

private theorem upper_no_double_eighteen (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9)
    (hPrevious : s.previousQ = 18) (hq18 : q = 18) : False := by
  rcases h with ⟨hs, ht, _hp, _hq, _hz, _hy, _next, _pb,
    hql, hqb, _hzl, _hzb, _hyl, _hyb, _pq, hqz, hzy⟩
  rcases hs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases ht with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  omega

private theorem phase_eighteen_left (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0)
    (hPhase : PulsePhase s 18 1 1 0) :
    p = 0 ∧ q = 0 ∧ z = 9 ∧ PulsePhase t 0 0 1 0 := by
  rcases h with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases hPhase with ⟨hPrev, hQL, hZL, hZB⟩
  unfold PulsePhase
  omega

private theorem phase_zero_left (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0)
    (hPhase : PulsePhase s 0 0 1 0) :
    (p = 2 ∧ q = 4 ∧ z = 4 ∧ PulsePhase t 4 0 0 0) ∨
      (p = 9 ∧ q = 18 ∧ z = 9 ∧ PulsePhase t 18 1 1 0) := by
  rcases h with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases hPhase with ⟨hPrev, hQL, hZL, hZB⟩
  unfold PulsePhase
  omega

private theorem phase_four (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0)
    (hPhase : PulsePhase s 4 0 0 0) :
    p = 0 ∧ q = 0 ∧ z = 4 ∧ PulsePhase t 0 0 0 1 := by
  rcases h with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases hPhase with ⟨hPrev, hQL, hZL, hZB⟩
  unfold PulsePhase
  omega

private theorem phase_zero_right (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0)
    (hPhase : PulsePhase s 0 0 0 1) :
    p = 9 ∧ q = 18 ∧ z = 9 ∧ PulsePhase t 18 1 0 1 := by
  rcases h with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases hPhase with ⟨hPrev, hQL, hZL, hZB⟩
  unfold PulsePhase
  omega

private theorem phase_fourteen (s t : PrefixCut) (p q z : Nat)
    (h : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0)
    (hPhase : PulsePhase s 14 1 1 1) :
    p = 9 ∧ q = 18 ∧ z = 14 ∧ PulsePhase t 18 1 1 0 := by
  rcases h with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  rcases hPhase with ⟨hPrev, hQL, hZL, hZB⟩
  unfold PulsePhase
  omega

/-- A symbolic five-cell obstruction on the continuous source-carry-one
fragment. These are equations at fixed offsets, not a new state closure. -/
private theorem five_cell_obstruction
    (S P Q Z Y : Nat → Nat) (K q : Nat)
    (hStart : ReignitionBeforeRows (samePrefixCut P Q Z Y K q)
      (samePrefixCut P Q Z Y K (q + 1))
      (S q) (P q) (Q q) (Z q) (backCarry S K (q + 1)))
    (hEdges : ∀ i, q ≤ i → i ≤ q + 5 →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, q < i → i ≤ q + 5 → LowImagePorts S P K i)
    (hPBack : ∀ i, q ≤ i → i ≤ q + 6 → backCarry P K i = 0)
    (hOn : ∀ i, q + 1 ≤ i → i ≤ q + 6 → carry S i = 1) : False := by
  let C : Nat → PrefixCut := fun n => samePrefixCut P Q Z Y K (q + n)
  let B : Nat → Nat := fun n => backCarry S K (q + n)
  have edge (n : Nat) (hn : n ≤ 5) :
      UpperEdge (C n) (C (n + 1)) (P (q + n)) (Q (q + n)) (Z (q + n)) 9 := by
    simpa only [C, Nat.add_assoc] using hEdges (q + n) (by omega) (by omega)
  have pb (n : Nat) (hn : n ≤ 6) : (C n).pBack = 0 := by
    change backCarry P K (q + n) = 0
    exact hPBack _ (by omega) (by omega)
  have im (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
      LowImagePorts S P K (q + n) := hImages _ (by omega) (by omega)
  have lo (n : Nat) (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
      carry S (q + n) = 1 := hOn _ (by omega) (by omega)
  have nextLo (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
      carry S (q + n + 1) = 1 := by
    simpa only [Nat.add_assoc] using lo (n + 1) (by omega) (by omega)
  have prev (n : Nat) (hn : n ≤ 5) :
      (C (n + 1)).previousQ = Q (q + n) := by
    rcases edge n hn with ⟨_bs, _bt, _p, _qq, _z, _y, hh, _rest⟩
    exact hh
  have zeroStep (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (hb : B n = 0) :
      Q (q + n) = 18 ∧ B (n + 1) = 0 := by
    have hx := active_back_zero S P K (q + n) (im n hn1 hn5)
      (lo n hn1 (by omega)) (nextLo n hn1 hn5) hb
    have ht := upper_twice _ _ _ _ _ (edge n hn5)
      (pb n (by omega)) (pb (n + 1) (by omega))
    refine ⟨by omega, ?_⟩
    simpa only [B, Nat.add_assoc] using hx.2.2
  have failAfter (n : Nat) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
      (hq18 : Q (q + n) = 18) (hb : B (n + 1) = 0) : False := by
    have hh := zeroStep (n + 1) (by omega) (by omega) hb
    have hp : (C (n + 1)).previousQ = 18 := by
      rw [prev n (by omega)]
      exact hq18
    exact upper_no_double_eighteen _ _ _ _ _ (edge (n + 1) (by omega)) hp hh.1
  have bZero (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
      (hp : P (q + n) = 0) : B (n + 1) = 1 := by
    have hh := active_image_zero S P K (q + n) (im n hn1 hn5)
      (lo n hn1 (by omega)) hp
    simpa only [B, Nat.add_assoc] using hh
  have bNine (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
      (hb : B n = 1) (hp : P (q + n) = 9) : B (n + 1) = 0 := by
    have hh := active_image_nine S P K (q + n) (im n hn1 hn5)
      (lo n hn1 (by omega)) hb hp
    simpa only [B, Nat.add_assoc] using hh
  have startEdge := edge 0 (by omega)
  rcases hStart with h10a | h14 | h10b | h13
  · have hb : B 1 = 0 := h10a.2.2.2.2.2.1
    have hh := zeroStep 1 (by omega) (by omega) hb
    exact failAfter 1 (by omega) (by omega) hh.1 hh.2
  · rcases h14 with ⟨_pr, _s14, _p9, hq18, _z14, hb1,
        _ql, _qb, _zl, _zb, hzl1, hzb0⟩
    have ph1 : PulsePhase (C 1) 18 1 1 0 := by
      rcases startEdge with ⟨_bs, bt, _p, _qq, _z, _y, hprev, _pb,
        hql, _qb, _zl, _zb, _yl, _yb, _pq, _qz, _zy⟩
      have hq18' : Q (q + 0) = 18 := by simpa only [Nat.add_zero] using hq18
      unfold PulsePhase
      change (C 1).previousQ = 18 ∧ (C 1).qLow = 1 ∧
        (C 1).zLow = 1 ∧ (C 1).zBack = 0
      rcases bt with ⟨_prev, _pb, _ql, _qb, _zl, _zb, _yl, _yb⟩
      have hzl : (C 1).zLow = 1 := hzl1
      have hzb : (C 1).zBack = 0 := hzb0
      have sql : (C 0).qLow ≤ 1 := (edge 0 (by omega)).1.2.2.1
      omega
    have p1 := phase_eighteen_left _ _ _ _ _ (edge 1 (by omega))
      (pb 1 (by omega)) (pb 2 (by omega)) ph1
    have hb2 := bZero 1 (by omega) (by omega) p1.1
    have p2 := phase_zero_left _ _ _ _ _ (edge 2 (by omega))
      (pb 2 (by omega)) (pb 3 (by omega)) p1.2.2.2
    rcases p2 with hTwo | hNine
    · have p3 := phase_four _ _ _ _ _ (edge 3 (by omega))
        (pb 3 (by omega)) (pb 4 (by omega)) hTwo.2.2.2
      have hb4 := bZero 3 (by omega) (by omega) p3.1
      have p4 := phase_zero_right _ _ _ _ _ (edge 4 (by omega))
        (pb 4 (by omega)) (pb 5 (by omega)) p3.2.2.2
      have hb5 := bNine 4 (by omega) (by omega) hb4 p4.1
      exact failAfter 4 (by omega) (by omega) p4.2.1 hb5
    · have hb3 := bNine 2 (by omega) (by omega) hb2 hNine.1
      exact failAfter 2 (by omega) (by omega) hNine.2.1 hb3
  · have hb : B 1 = 0 := h10b.2.2.2.2.2.1
    have hh := zeroStep 1 (by omega) (by omega) hb
    exact failAfter 1 (by omega) (by omega) hh.1 hh.2
  · rcases h13 with ⟨_pr, _s13, _p7, hq14, _z14, hb1,
        _ql, _qb, _zl, _zb, hzl1, hzb1⟩
    have ph1 : PulsePhase (C 1) 14 1 1 1 := by
      rcases startEdge with ⟨_bs, bt, _p, _qq, _z, _y, hprev, _pb,
        hql, _qb, _zl, _zb, _yl, _yb, _pq, _qz, _zy⟩
      have hq14' : Q (q + 0) = 14 := by simpa only [Nat.add_zero] using hq14
      unfold PulsePhase
      change (C 1).previousQ = 14 ∧ (C 1).qLow = 1 ∧
        (C 1).zLow = 1 ∧ (C 1).zBack = 1
      rcases bt with ⟨_prev, _pb, _ql, _qb, _zl, _zb, _yl, _yb⟩
      have hzl : (C 1).zLow = 1 := hzl1
      have hzb : (C 1).zBack = 1 := hzb1
      have sql : (C 0).qLow ≤ 1 := (edge 0 (by omega)).1.2.2.1
      omega
    have p1 := phase_fourteen _ _ _ _ _ (edge 1 (by omega))
      (pb 1 (by omega)) (pb 2 (by omega)) ph1
    have hb2 := bNine 1 (by omega) (by omega) hb1 p1.1
    exact failAfter 1 (by omega) (by omega) p1.2.1 hb2

private theorem first_fall_or_on (f : Nat → Nat) (a : Nat)
    (hStart : f a = 1) :
    ∀ n, (∀ i, a ≤ i → i ≤ a + n → f i ≤ 1) →
      (∀ i, a ≤ i → i ≤ a + n → f i = 1) ∨
      ∃ d, a ≤ d ∧ d < a + n ∧
        (∀ i, a ≤ i → i ≤ d → f i = 1) ∧ f (d + 1) = 0 := by
  intro n
  induction n with
  | zero =>
      intro _hb
      apply Or.inl
      intro i hai hi
      have he : i = a := by omega
      rw [he]
      exact hStart
  | succ n ih =>
      intro hb
      rcases ih (by intro i hai hi; apply hb i hai; omega) with hOn | hFall
      · by_cases hz : f (a + n + 1) = 0
        · exact Or.inr ⟨a + n, by omega, by omega, hOn, hz⟩
        · have hBit := hb (a + n + 1) (by omega) (by omega)
          have hOne : f (a + n + 1) = 1 := by omega
          apply Or.inl
          intro i hai hi
          by_cases hin : i ≤ a + n
          · exact hOn i hai hin
          · have he : i = a + n + 1 := by omega
            rw [he]
            exact hOne
      · obtain ⟨d, had, hdn, hBefore, hZero⟩ := hFall
        exact Or.inr ⟨d, had, by omega, hBefore, hZero⟩

def SourcePulseReturnAt (S P : Nat → Nat) (K q d : Nat) : Prop :=
  q < d ∧ (∀ i, q + 1 ≤ i → i ≤ d → carry S i = 1) ∧
    carry S (d + 1) = 0 ∧ S d ≤ 4 ∧ backCarry S K d = 0 ∧
    P d = 2 * S d + 1 + backCarry S K (d + 1)

def SourcePulseAlternative (S P : Nat → Nat) (K r q : Nat) : Prop :=
  r ≤ q + 5 ∨ ∃ d, d ≤ q + 5 ∧ d < r ∧ SourcePulseReturnAt S P K q d

/-- If the same first Y-high is not within five columns, the true source
carry returns to zero within five columns, with its complete local image.
No assertion is made that it remains zero after this first return. -/
theorem reignition_before_exit_returns
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q) (hqr : q < r) :
    SourcePulseAlternative S P K r q := by
  by_cases hNear : r ≤ q + 5
  · exact Or.inl hNear
  · have hFar : q + 5 < r := by omega
    have hClass := hRe.1
    have hrm := hClass.2.1
    have hExit := hClass.2.2.1
    have hReignition := hRe.2.1
    have hq4 := hReignition.1
    have hStartOne : carry S (q + 1) = 1 := hReignition.2.2.2.2.2.2.1
    have hEven : ∀ i, i < r → Q i % 2 = 0 := hRe.2.2.2.2.2.1
    have hBefore := hRe.2.2.2.2.2.2.2.2.1 hqr
    have hEdgeAt (i : Nat) (hqi : q ≤ i) (hi5 : i ≤ q + 5) :
        UpperEdge (samePrefixCut P Q Z Y K i)
          (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9 := by
      have hY9 := hExit.before i (by omega) (by omega)
      simpa only [hY9] using same_upper_edge P Q Z Y A K m i
        hRows hFirst (by omega) (by omega)
    have hImageAt (i : Nat) (hqi : q < i) (hi5 : i ≤ q + 5) :
        LowImagePorts S P K i := by
      have hiK : i < K := Nat.lt_trans (show i < m by omega) hFirst.valid
      exact nongrowing_low_image_ports S P K i hS hNG hiK
        (hSP i hiK) (hFirst.before i (by omega))
    have hPBack (i : Nat) (hqi : q ≤ i) (hi6 : i ≤ q + 6) :
        backCarry P K i = 0 := by
      have hiPrev : i - 1 < r := by omega
      have he := hEven (i - 1) hiPrev
      have hiK : i < K := Nat.lt_trans (show i < m by omega) hFirst.valid
      have hz := next_column_no_overflow P K (i - 1) (by omega)
        hRows.p_admissible.2.2.2.1 hRows.p_nongrowth
      have ix0 : i - 1 + 1 = i := by omega
      have ix1 : K - 1 - (i - 1) = K - i := by omega
      rw [ix0] at hz
      rw [hRows.pw_columns (i - 1) (by omega),
        hFirst.low_carries (i - 1) (by omega),
        hFirst.low_carries i (by omega)] at hz
      have hz' :
          Q (i - 1) + 10 * backCarry P K (i - 1) =
            2 * P (i - 1) + backCarry P K i := by
        simpa only [backCarry, ix0, ix1, Nat.zero_add, Nat.add_zero] using hz
      have hb := backCarry_bounded P K i hRows.p_admissible.2.2.1
      omega
    have hBit : ∀ i, q + 1 ≤ i → i ≤ q + 1 + 5 → carry S i ≤ 1 := by
      intro i hqi hi
      apply carry_bounded S K hS.2.2.1 i
      have hrK : r < K := Nat.lt_trans hrm hFirst.valid
      omega
    have hSearch := first_fall_or_on (carry S) (q + 1) hStartOne 5 hBit
    rcases hSearch with hOn | hFall
    · have hOn' : ∀ i, q + 1 ≤ i → i ≤ q + 6 → carry S i = 1 := by
        intro i hqi hi
        exact hOn i hqi (by omega)
      exact False.elim (five_cell_obstruction S P Q Z Y K q
        hBefore.2 hEdgeAt hImageAt hPBack hOn')
    · obtain ⟨d, hqd, hd6, hOn, hZero⟩ := hFall
      have hd5 : d ≤ q + 5 := by omega
      have hdR : d < r := by omega
      have hLow : carry S d = 1 := hOn d hqd (by omega)
      have hPorts := source_one_return_ports S P K d
        (hImageAt d (by omega) hd5) hLow hZero
      apply Or.inr
      exact ⟨d, hd5, hdR, by omega, hOn, hZero, hPorts.1, hPorts.2.1, hPorts.2.2⟩

#print axioms source_one_return_ports
#print axioms SourcePulseReturnAt
#print axioms SourcePulseAlternative
#print axioms reignition_before_exit_returns


/-- The five-column conclusion needs the actual starting row and local
row/carry data. It does not require this edge to be the first reignition. -/
theorem pulse_returns_of_before_rows
    (S P Q Z Y : Nat → Nat) (K r a : Nat)
    (hStart : ReignitionBeforeRows (samePrefixCut P Q Z Y K a)
      (samePrefixCut P Q Z Y K (a + 1))
      (S a) (P a) (Q a) (Z a) (backCarry S K (a + 1)))
    (hOne : carry S (a + 1) = 1)
    (hEdges : ∀ i, a ≤ i → i < r →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, a < i → i < r → LowImagePorts S P K i)
    (hPBack : ∀ i, a ≤ i → i ≤ r → backCarry P K i = 0)
    (hBits : ∀ i, a + 1 ≤ i → i ≤ r → carry S i ≤ 1) :
    SourcePulseAlternative S P K r a := by
  by_cases hNear : r ≤ a + 5
  · exact Or.inl hNear
  · have hFar : a + 5 < r := by omega
    have hBit : ∀ i, a + 1 ≤ i → i ≤ a + 1 + 5 → carry S i ≤ 1 := by
      intro i hai hi
      exact hBits i hai (by omega)
    have hSearch := first_fall_or_on (carry S) (a + 1) hOne 5 hBit
    rcases hSearch with hOn | hFall
    · have hOn' : ∀ i, a + 1 ≤ i → i ≤ a + 6 → carry S i = 1 := by
        intro i hai hi
        exact hOn i hai (by omega)
      exact False.elim (five_cell_obstruction S P Q Z Y K a hStart
        (by intro i hai hi; exact hEdges i hai (by omega))
        (by intro i hai hi; exact hImages i hai (by omega))
        (by intro i hai hi; exact hPBack i hai (by omega))
        hOn')
    · obtain ⟨d, had, hd6, hOn, hZero⟩ := hFall
      have hd5 : d ≤ a + 5 := by omega
      have hdR : d < r := by omega
      have hLow : carry S d = 1 := hOn d had (by omega)
      have hPorts := source_one_return_ports S P K d
        (hImages d (by omega) hdR) hLow hZero
      apply Or.inr
      exact ⟨d, hd5, hdR, by omega, hOn, hZero, hPorts.1, hPorts.2.1, hPorts.2.2⟩

#print axioms pulse_returns_of_before_rows


/-- The existing first-fall search applied to the complementary bit.
No new state enumeration or induction is introduced. -/
theorem first_rise_or_zero (f : Nat → Nat) (a : Nat) (hStart : f a = 0) :
    ∀ n, (∀ i, a ≤ i → i ≤ a + n → f i ≤ 1) →
      (∀ i, a ≤ i → i ≤ a + n → f i = 0) ∨
        ∃ d, a ≤ d ∧ d < a + n ∧
          (∀ i, a ≤ i → i ≤ d → f i = 0) ∧ f (d + 1) = 1 := by
  intro n hBits
  have hComplement : (fun i => 1 - f i) a = 1 := by
    dsimp only
    omega
  have hSearch := first_fall_or_on (fun i => 1 - f i) a hComplement n
    (by intro i _hai _hin; omega)
  rcases hSearch with hZero | hRise
  · apply Or.inl
    intro i hai hin
    have hh := hZero i hai hin
    dsimp only at hh
    omega
  · obtain ⟨d, had, hdn, hZero, hNext⟩ := hRise
    apply Or.inr
    refine ⟨d, had, hdn, ?_, ?_⟩
    · intro i hai hid
      have hh := hZero i hai hid
      dsimp only at hh
      omega
    · have hb := hBits (d + 1) (by omega) (by omega)
      dsimp only at hNext
      omega

#print axioms first_rise_or_zero

end Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
