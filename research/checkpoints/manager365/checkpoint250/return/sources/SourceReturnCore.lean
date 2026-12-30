import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

/-!
Actual source rows at the first return and its successor.
The existing prefix certificate is transported by its public step theorem;
no certificate closure or finite projection is regenerated.
SOURCE_ONLY_UNCOMPILED. The local counterpattern is not a symmetric word.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

set_option autoImplicit false
set_option Elab.async false

def ReturnPhase (s : PrefixCut) (previous low zl zb : Nat) : Prop :=
  s.previousQ = previous ∧ s.qLow = low ∧ s.zLow = zl ∧ s.zBack = zb

def ReturnRowCases (s t : PrefixCut) (source p q z inner : Nat) : Prop :=
  s.pBack = 0 ∧ t.pBack = 0 ∧
  s.yLow = 0 ∧ s.yBack = 1 ∧ t.yLow = 0 ∧ t.yBack = 1 ∧
  ((source = 0 ∧ p = 2 ∧ q = 4 ∧ z = 4 ∧ inner = 1 ∧
      ReturnPhase s 0 0 1 0 ∧ s.qBack = 0 ∧ ReturnPhase t 4 0 0 0) ∨
    (source = 3 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 18 1 0 1 ∧ s.qBack = 1 ∧ ReturnPhase t 14 1 1 1) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 9 ∧ inner = 0 ∧
      s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      ((s.zLow = 1 ∧ s.zBack = 0 ∧ ReturnPhase t 18 1 1 0) ∨
        (s.zLow = 0 ∧ s.zBack = 1 ∧ ReturnPhase t 18 1 0 1))) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 14 1 1 1 ∧ s.qBack = 1 ∧ ReturnPhase t 18 1 1 0))

private theorem return_scalar_cases (s t : PrefixCut) (source p q z inner : Nat)
    (hI : PrefixInvariant s) (hE : UpperEdge s t p q z 9)
    (hs : s.pBack = 0) (ht : t.pBack = 0)
    (hYL : s.yLow = 0) (hYB : s.yBack = 1)
    (hSource : source ≤ 4) (hInner : inner ≤ 1)
    (hImage : p = 2 * source + 1 + inner) :
    ReturnRowCases s t source p q z inner := by
  have hShape := invariant_y01_shape s hI hYL hYB
  rcases hE with ⟨_bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, hyl, hyb, hpq, hqz, hzy⟩
  rcases hShape with ⟨bs, hCases⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, syl, syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, tyl, tyb⟩
  unfold ReturnRowCases
  refine ⟨hs, ht, hYL, hYB, by omega, by omega, ?_⟩
  rcases hCases with h0 | h4 | h18 | h14 | h9 | h13 | h5
  · rcases h0 with ⟨_pb0, hPrev, hQL, hZ⟩
    rcases hZ with ⟨hZL, hZB⟩ | ⟨hZL, hZB⟩ <;>
      unfold ReturnPhase <;> omega
  · rcases h4 with ⟨_pb0, hPrev, hQL, hZL, hZB⟩
    unfold ReturnPhase
    omega
  · rcases h18 with ⟨_pb0, hPrev, hQL, hZ⟩
    rcases hZ with ⟨hZL, hZB⟩ | ⟨hZL, hZB⟩ <;>
      unfold ReturnPhase <;> omega
  · rcases h14 with ⟨_pb0, hPrev, hQL, hZL, hZB⟩
    unfold ReturnPhase
    omega
  · have hh := h9.1
    omega
  · have hh := h13.1
    omega
  · have hh := h5.1
    omega

private theorem zero_source_images (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i) (hl : carry S i = 0) :
    (backCarry S K i = 1 → P i = 0 →
      S i = 10 ∧ carry S (i + 1) = 1 ∧ backCarry S K (i + 1) = 0) ∧
    (backCarry S K i = 0 → P i = 9 →
      S i = 4 ∧ carry S (i + 1) = 0 ∧ backCarry S K (i + 1) = 1) ∧
    (backCarry S K i = 0 → P i = 0 →
      S i = 0 ∧ carry S (i + 1) = 0 ∧ backCarry S K (i + 1) = 0) ∧
    (backCarry S K i = 0 → P i = 7 →
      S i = 3 ∧ carry S (i + 1) = 0 ∧ backCarry S K (i + 1) = 1) := by
  rcases h with ⟨_hl, _hn, _hb, hi, hCases⟩
  rcases hCases with hLow | hNine | hHigh
  · rcases hLow with ⟨hs, hn, hb, he⟩
    omega
  · rcases hNine with ⟨hs, h01 | h10 | h11⟩
    · rcases h01 with ⟨_hl, hi1, hn0, hb1, hp9⟩
      omega
    · have hh := h10.1
      omega
    · have hh := h11.1
      omega
  · rcases hHigh with ⟨hs, hu, hn, hb, he⟩
    omega

private theorem successor_phase_rows (s t : PrefixCut) (p q z : Nat)
    (hE : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0) :
    (ReturnPhase s 4 0 0 0 →
      p = 0 ∧ q = 0 ∧ z = 4 ∧ ReturnPhase t 0 0 0 1) ∧
    (ReturnPhase s 14 1 1 1 →
      p = 9 ∧ q = 18 ∧ z = 14 ∧ ReturnPhase t 18 1 1 0) ∧
    (ReturnPhase s 18 1 1 0 →
      p = 0 ∧ q = 0 ∧ z = 9 ∧ ReturnPhase t 0 0 1 0) ∧
    (ReturnPhase s 18 1 0 1 →
      (p = 0 ∧ q = 0 ∧ z = 9 ∧ ReturnPhase t 0 0 0 1) ∨
      (p = 7 ∧ q = 14 ∧ z = 14 ∧ ReturnPhase t 14 1 1 1)) := by
  rcases hE with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, syl, syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, tyl, tyb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨hPrev, hQL, hZL, hZB⟩
    unfold ReturnPhase
    omega

def ReturnSuccessorRows (S P Q Z Y : Nat → Nat) (K d : Nat) : Prop :=
  Y (d + 1) = 9 ∧
  (S d = 0 →
    S (d + 1) = 10 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 4 ∧
    carry S (d + 2) = 1 ∧ backCarry S K (d + 2) = 0 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1) ∧
  (S d = 3 →
    S (d + 1) = 4 ∧ P (d + 1) = 9 ∧ Q (d + 1) = 18 ∧ Z (d + 1) = 14 ∧
    carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 18 1 1 0) ∧
  (S d = 4 →
    (S (d + 1) = 0 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 9 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 0 ∧
      ((ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 1 0 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 1 0) ∨
        (ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1))) ∨
    (S (d + 1) = 3 ∧ P (d + 1) = 7 ∧ Q (d + 1) = 14 ∧ Z (d + 1) = 14 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 14 1 1 1))

private theorem successor_from_return_cases
    (S P Q Z Y : Nat → Nat) (K d : Nat)
    (hCases : ReturnRowCases (samePrefixCut P Q Z Y K d)
      (samePrefixCut P Q Z Y K (d + 1))
      (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)))
    (hImage : LowImagePorts S P K (d + 1)) (hLow : carry S (d + 1) = 0)
    (hEdge : UpperEdge (samePrefixCut P Q Z Y K (d + 1))
      (samePrefixCut P Q Z Y K (d + 2))
      (P (d + 1)) (Q (d + 1)) (Z (d + 1)) 9)
    (hPB : backCarry P K (d + 1) = 0) (hPBNext : backCarry P K (d + 2) = 0)
    (hY : Y (d + 1) = 9) :
    ReturnSuccessorRows S P Q Z Y K d := by
  have hPhase := successor_phase_rows _ _ _ _ _ hEdge hPB hPBNext
  have hSource := zero_source_images S P K (d + 1) hImage hLow
  have ix : d + 1 + 1 = d + 2 := by omega
  rw [ix] at hSource
  rcases hCases with ⟨_pb, _tpb, _yl, _yb, _tyl, _tyb, hCases⟩
  unfold ReturnSuccessorRows
  refine ⟨hY, ?_, ?_, ?_⟩
  · intro h0
    rcases hCases with hc | hc | hc | hc
    · rcases hc with ⟨_s0, _p2, _q4, _z4, hb1, _phase, _qb, ht⟩
      have he := hPhase.1 ht
      have hs := hSource.1 hb1 he.1
      exact ⟨hs.1, he.1, he.2.1, he.2.2.1, hs.2.1, hs.2.2, he.2.2.2⟩
    · have hh := hc.1
      omega
    · have hh := hc.1
      omega
    · have hh := hc.1
      omega
  · intro h3
    rcases hCases with hc | hc | hc | hc
    · have hh := hc.1
      omega
    · rcases hc with ⟨_s3, _p7, _q14, _z14, hb0, _phase, _qb, ht⟩
      have he := hPhase.2.1 ht
      have hs := hSource.2.1 hb0 he.1
      exact ⟨hs.1, he.1, he.2.1, he.2.2.1, hs.2.1, hs.2.2, he.2.2.2⟩
    · have hh := hc.1
      omega
    · have hh := hc.1
      omega
  · intro h4
    have leftCase (ht : ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 1 0) :=
      hPhase.2.2.1 ht
    rcases hCases with hc | hc | hc | hc
    · have hh := hc.1
      omega
    · have hh := hc.1
      omega
    · rcases hc with ⟨_s4, _p9, _q18, _z9, hb0, _prev, _ql, _qb, hPorts⟩
      rcases hPorts with ⟨_zl, _zb, ht⟩ | ⟨_zl, _zb, ht⟩
      · have he := leftCase ht
        have hs := hSource.2.2.1 hb0 he.1
        exact Or.inl ⟨hs.1, he.1, he.2.1, he.2.2.1, hs.2.1, hs.2.2,
          Or.inl ⟨ht, he.2.2.2⟩⟩
      · rcases hPhase.2.2.2 ht with he | he
        · have hs := hSource.2.2.1 hb0 he.1
          exact Or.inl ⟨hs.1, he.1, he.2.1, he.2.2.1, hs.2.1, hs.2.2,
            Or.inr ⟨ht, he.2.2.2⟩⟩
        · have hs := hSource.2.2.2 hb0 he.1
          exact Or.inr ⟨hs.1, he.1, he.2.1, he.2.2.1, hs.2.1, hs.2.2,
            ht, he.2.2.2⟩
    · rcases hc with ⟨_s4, _p9, _q18, _z14, hb0, _phase, _qb, ht⟩
      have he := leftCase ht
      have hs := hSource.2.2.1 hb0 he.1
      exact Or.inl ⟨hs.1, he.1, he.2.1, he.2.2.1, hs.2.1, hs.2.2,
        Or.inl ⟨ht, he.2.2.2⟩⟩

def SourceReturnTransition (S P Q Z Y : Nat → Nat) (K r d : Nat) : Prop :=
  ReturnRowCases (samePrefixCut P Q Z Y K d)
    (samePrefixCut P Q Z Y K (d + 1))
    (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)) ∧
  (d + 1 < r →
    ReturnSuccessorRows S P Q Z Y K d ∧
    (carry S (d + 2) = 1 ↔ S d = 0) ∧
    (carry S (d + 2) = 0 ↔ S d = 3 ∨ S d = 4))

private theorem successor_carry_cases
    (S P Q Z Y : Nat → Nat) (K d : Nat)
    (hRows : ReturnRowCases (samePrefixCut P Q Z Y K d)
      (samePrefixCut P Q Z Y K (d + 1))
      (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)))
    (hNext : ReturnSuccessorRows S P Q Z Y K d) :
    (carry S (d + 2) = 1 ↔ S d = 0) ∧
    (carry S (d + 2) = 0 ↔ S d = 3 ∨ S d = 4) := by
  have hValues : S d = 0 ∨ S d = 3 ∨ S d = 4 := by
    rcases hRows with ⟨_pb, _tpb, _yl, _yb, _tyl, _tyb, h0 | h3 | h4 | h4⟩
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h3.1)
    · exact Or.inr (Or.inr h4.1)
    · exact Or.inr (Or.inr h4.1)
  rcases hValues with h0 | h3 | h4
  · rcases hNext.2.1 h0 with ⟨_s, _p, _q, _z, hCarry, _back, _phase⟩
    constructor <;> omega
  · rcases hNext.2.2.1 h3 with ⟨_s, _p, _q, _z, hCarry, _back, _phase⟩
    constructor <;> omega
  · rcases hNext.2.2.2 h4 with hZero | hThree
    · rcases hZero with ⟨_s, _p, _q, _z, hCarry, _back, _phases⟩
      constructor <;> omega
    · rcases hThree with ⟨_s, _p, _q, _z, hCarry, _back, _phase, _nextPhase⟩
      constructor <;> omega

private theorem prefix_transport
    (P Q Z Y A : Nat → Nat) (K m j q d : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hq3 : 3 ≤ q) (hqd : q ≤ d) (hdm : d < m) (hdj : d ≤ j)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hStart : PrefixInvariant (samePrefixCut P Q Z Y K q)) :
    PrefixInvariant (samePrefixCut P Q Z Y K d) := by
  have go : ∀ n, q + n ≤ d →
      PrefixInvariant (samePrefixCut P Q Z Y K (q + n)) := by
    intro n
    induction n with
    | zero =>
        intro _hn
        simpa only [Nat.add_zero] using hStart
    | succ n ih =>
        intro hn
        have hPrev := ih (by omega)
        have hEdge := same_prefix_edge P Q Z Y A K (q + n) hRows
          (by omega) (Nat.lt_trans (show q + n < m by omega) hFirst.valid)
          (hFirst.low_carries (q + n) (by omega))
          (hFirst.low_carries (q + n + 1) (by omega))
          (hFirst.before (q + n) (by omega))
          (hBand (q + n) (by omega) (by omega))
        have hh := prefix_invariant_step _ _ _ _ _ _ hPrev hEdge
        simpa only [Nat.add_succ] using hh
  have ix : q + (d - q) = d := by omega
  simpa only [ix] using go (d - q) (by omega)

/-- Reusable true-return law under the SAME original reignition anchor.
The source carry may have returned or reignited earlier: only the actual
one-to-zero drop at d is required. The prefix transport is independent
of that source-carry history. No renewed zero band is asserted. -/
theorem carry_return_transition
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0) :
    SourceReturnTransition S P Q Z Y K r d := by
  have hClass := hRe.1
  have hrj := hClass.1
  have hrm := hClass.2.1
  have hExit := hClass.2.2.1
  have hq4 := hRe.2.1.1
  have hI0 := hRe.2.2.1
  have hEven : ∀ i, i < r → Q i % 2 = 0 := hRe.2.2.2.2.2.1
  have hdK : d < K := Nat.lt_trans (show d < m by omega) hFirst.valid
  have hImageD := nongrowing_low_image_ports S P K d hS hNG
    hdK (hSP d hdK) (hFirst.before d (by omega))
  have hReturnPorts := source_one_return_ports S P K d hImageD hLow hDrop
  have hSmall := hReturnPorts.1
  have hSourceImage := hReturnPorts.2.2
  have hInner := backCarry_bounded S K (d + 1) hS.2.2.1
  have hID := prefix_transport P Q Z Y A K m j q d hRows hFirst
    (by omega) (by omega) (by omega) (by omega) hBand hI0
  have hPB (i : Nat) (hi4 : 4 ≤ i) (hir : i ≤ r) :
      backCarry P K i = 0 := by
    have he := same_upper_edge P Q Z Y A K m (i - 1)
      hRows hFirst (by omega) (by omega)
    have hEvenPrev := hEven (i - 1) (by omega)
    rcases he with ⟨_bs, bt, _p, _q, _z, _y, _next, _pb,
      _ql, _qb, _zl, _zb, _yl, _yb, hpq, _qz, _zy⟩
    have htBound := bt.2.1
    have htZero : (samePrefixCut P Q Z Y K (i - 1 + 1)).pBack = 0 := by omega
    have ix : i - 1 + 1 = i := by omega
    simpa only [samePrefixCut, backCarry, ix] using htZero
  have edge (i : Nat) (hi3 : 3 ≤ i) (hir : i < r) :
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9 := by
    have hy := hExit.before i hi3 hir
    simpa only [hy] using same_upper_edge P Q Z Y A K m i hRows hFirst
      hi3 (by omega)
  have hYCuts := hExit.cuts d (by omega) (by omega)
  have hCases := return_scalar_cases _ _ _ _ _ _ _ hID (edge d (by omega) hdr)
    (hPB d (by omega) (by omega)) (hPB (d + 1) (by omega) (by omega))
    hYCuts.1 hYCuts.2 hSmall hInner hSourceImage
  refine ⟨hCases, ?_⟩
  intro hNext
  have hiK : d + 1 < K := Nat.lt_trans (show d + 1 < m by omega) hFirst.valid
  have hImage := nongrowing_low_image_ports S P K (d + 1) hS hNG
    hiK (hSP (d + 1) hiK) (hFirst.before (d + 1) (by omega))
  have hEdge := edge (d + 1) (by omega) hNext
  have ix : d + 1 + 1 = d + 2 := by omega
  rw [ix] at hEdge
  have hSuccessor := successor_from_return_cases S P Q Z Y K d hCases hImage hDrop hEdge
    (hPB (d + 1) (by omega) (by omega))
    (hPB (d + 2) (by omega) (by omega))
    (hExit.before (d + 1) (by omega) hNext)
  exact ⟨hSuccessor, successor_carry_cases S P Q Z Y K d hCases hSuccessor⟩

/-- Apply the reusable law to the SAME first endpoint supplied by the
bounded pulse theorem. The full original SourcePulseReturnAt is retained. -/
theorem first_return_transition
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hReturn : SourcePulseReturnAt S P K q d) (hdr : d < r) :
    SourceReturnTransition S P Q Z Y K r d := by
  have hqd := hReturn.1
  have hLow : carry S d = 1 := hReturn.2.1 d (by omega) (by omega)
  exact carry_return_transition S P Q Z Y A K m j r q d
    hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hReturn.2.2.1

/-- Two fixed local edges show why a carry return is not a renewed zero
band. Their three literal prefix cuts have fixed witnesses0,2,13 in the
existing certificate. No symmetric word, canonical digits, first-return
history or actual196 orbit is claimed. -/
theorem local_return_then_reignition :
    let s : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 1, 0, 0, 1⟩⟩
    let t : EarlierCut := ⟨0, 1, ⟨4, 0, 0, 0, 0, 0, 0, 1⟩⟩
    let u : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 0, 1, 0, 1⟩⟩
    PrefixInvariant s.prefix ∧ PrefixInvariant t.prefix ∧ PrefixInvariant u.prefix ∧
    EarlierEdge s t 0 2 4 4 9 ∧ EarlierEdge t u 10 0 0 4 9 ∧
    s.sourceLow = 1 ∧ t.sourceLow = 0 ∧ u.sourceLow = 1 := by
  dsimp only
  refine ⟨⟨⟨0, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩,
    ⟨⟨13, by decide⟩, rfl⟩, ?_, ?_, rfl, rfl, rfl⟩
  · unfold EarlierEdge PrefixEdge PrefixBounded PrefixSafe
    decide
  · unfold EarlierEdge PrefixEdge PrefixBounded PrefixSafe
    decide

#print axioms ReturnPhase
#print axioms ReturnRowCases
#print axioms ReturnSuccessorRows
#print axioms SourceReturnTransition
#print axioms carry_return_transition
#print axioms first_return_transition
#print axioms local_return_then_reignition

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
