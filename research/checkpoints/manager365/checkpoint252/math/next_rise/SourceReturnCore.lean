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


private theorem rising_source_ports (S P : Nat → Nat) (K a : Nat)
    (h : LowImagePorts S P K a)
    (hLow : carry S a = 0) (hNext : carry S (a + 1) = 1) :
    10 ≤ S a ∧ S a ≤ 14 ∧ backCarry S K a = 1 ∧
      backCarry S K (a + 1) ≤ 1 ∧
      P a + 20 = 2 * S a + backCarry S K (a + 1) := by
  rcases h with ⟨_hl, _hn, _hb, hInner, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · have hh := hSmall.2.1
    omega
  · rcases hNine.2 with h01 | h10 | h11
    · have hh := h01.2.2.1
      omega
    · have hh := h10.1
      omega
    · have hh := h11.1
      omega
  · rcases hHigh with ⟨hTen, hFourteen, _hn, hBack, hImage⟩
    exact ⟨hTen, hFourteen, hBack, hInner, by omega⟩

private theorem positive_predecessor_from_inner_one
    (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hNext : carry S (i + 1) = 0)
    (hInner : backCarry S K (i + 1) = 1) :
    0 < P i := by
  rcases h with ⟨_hl, _hn, _hb, _hi, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · have hImage := hSmall.2.2.2
    omega
  · rcases hNine.2 with h01 | h10 | h11
    · have hImage := h01.2.2.2.2
      omega
    · have hh := h10.2.2.1
      omega
    · have hh := h11.2.2.1
      omega
  · have hh := hHigh.2.2.1
    omega

private theorem even_previous_back_zero
    (P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hi4 : 4 ≤ i) (him : i < m) (hEven : Q (i - 1) % 2 = 0) :
    backCarry P K i = 0 := by
  have he := same_upper_edge P Q Z Y A K m (i - 1)
    hRows hFirst (by omega) (by omega)
  rcases he with ⟨_bs, bt, _p, _q, _z, _y, _next, _pb,
    _ql, _qb, _zl, _zb, _yl, _yb, hpq, _qz, _zy⟩
  have htBound := bt.2.1
  have htZero : (samePrefixCut P Q Z Y K (i - 1 + 1)).pBack = 0 := by omega
  have ix : i - 1 + 1 = i := by omega
  rw [ix] at htZero
  exact htZero

/-- Every later genuine rising edge inherits the same four starting rows.
The original q is retained only as the prefix-certificate anchor.
Previous-Q4 is allowed: no oddness is asserted after a previous return. -/
theorem later_rising_edge_rows
    (S P Q Z Y A : Nat → Nat) (K m j r q a : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqa : q ≤ a) (har : a < r)
    (hLow : carry S a = 0) (hNext : carry S (a + 1) = 1) :
    PrefixInvariant (samePrefixCut P Q Z Y K a) ∧
      10 ≤ S a ∧ S a ≤ 14 ∧ backCarry S K a = 1 ∧
      backCarry S K (a + 1) ≤ 1 ∧
      P a + 20 = 2 * S a + backCarry S K (a + 1) ∧
      0 < P (a - 1) ∧ Q (a - 1) = 2 * P (a - 1) ∧
      (Q (a - 1) = 4 ∨ Q (a - 1) = 14 ∨ Q (a - 1) = 18) ∧
      Y a = 9 ∧
      ReignitionBeforeRows (samePrefixCut P Q Z Y K a)
        (samePrefixCut P Q Z Y K (a + 1))
        (S a) (P a) (Q a) (Z a) (backCarry S K (a + 1)) := by
  have hClass := hRe.1
  have hrj := hClass.1
  have hrm := hClass.2.1
  have hExit := hClass.2.2.1
  have hq4 := hRe.2.1.1
  have hI0 := hRe.2.2.1
  have hEven : ∀ i, i < r → Q i % 2 = 0 := hRe.2.2.2.2.2.1
  have haK : a < K := Nat.lt_trans (show a < m by omega) hFirst.valid
  have hImageA := nongrowing_low_image_ports S P K a hS hNG
    haK (hSP a haK) (hFirst.before a (by omega))
  have hSource := rising_source_ports S P K a hImageA hLow hNext
  rcases hSource with ⟨hTen, hFourteen, hSourceBack, hInner, hImage⟩
  have hIA := prefix_transport P Q Z Y A K m j q a hRows hFirst
    (by omega) hqa (by omega) (by omega) hBand hI0
  have hPBack := even_previous_back_zero P Q Z Y A K m a hRows hFirst
    (by omega) (by omega) (hEven (a - 1) (by omega))
  have hPrevious := zero_back_predecessor P Q Z Y A K m a
    hRows hFirst (by omega) (by omega) hPBack
  have hPrevK : a - 1 < K :=
    Nat.lt_trans (show a - 1 < m by omega) hFirst.valid
  have hImagePrev := nongrowing_low_image_ports S P K (a - 1) hS hNG
    hPrevK (hSP (a - 1) hPrevK) (hFirst.before (a - 1) (by omega))
  have ix : a - 1 + 1 = a := by omega
  have hPositive := positive_predecessor_from_inner_one S P K (a - 1)
    hImagePrev (by rw [ix]; exact hLow) (by rw [ix]; exact hSourceBack)
  have hY9 := hExit.before a (by omega) har
  have hYCuts := hExit.cuts a (by omega) (by omega)
  have hEdgeA := same_upper_edge P Q Z Y A K m a
    hRows hFirst (by omega) (by omega)
  rw [hY9] at hEdgeA
  have hRowsA := rising_row_of_positive_predecessor
    (samePrefixCut P Q Z Y K a) (samePrefixCut P Q Z Y K (a + 1))
    (S a) (P a) (Q a) (Z a) (backCarry S K (a + 1)) (P (a - 1))
    hEdgeA hIA hYCuts.1 hYCuts.2 hPBack (hEven a har)
    hPrevious.2 hPositive hTen hFourteen hInner hImage
  exact ⟨hIA, hTen, hFourteen, hSourceBack, hInner, hImage,
    hPositive, hPrevious.2, hRowsA.1, hY9, hRowsA.2⟩

/-- The five-column alternative applies to every actual rising edge before
the SAME exit. It neither renames that edge as the first reignition nor
asserts a zero band after any return. -/
theorem every_rising_edge_before_exit_returns
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q) :
    ∀ a, q ≤ a → a < r → carry S a = 0 → carry S (a + 1) = 1 →
      SourcePulseAlternative S P K r a := by
  intro a hqa har hLow hNext
  have hClass := hRe.1
  have hrm := hClass.2.1
  have hExit := hClass.2.2.1
  have hq4 := hRe.2.1.1
  have hEven : ∀ i, i < r → Q i % 2 = 0 := hRe.2.2.2.2.2.1
  have hA := later_rising_edge_rows S P Q Z Y A K m j r q a
    hS hNG hSP hRows hFirst hBand hRe hqa har hLow hNext
  rcases hA with ⟨_hI, _hTen, _hFourteen, _hBack, _hInner, _hImage,
    _hPositive, _hPreviousImage, _hPreviousCases, _hY9, hStart⟩
  apply pulse_returns_of_before_rows S P Q Z Y K r a hStart hNext
  · intro i hai hir
    have hY9 := hExit.before i (by omega) hir
    have hEdge := same_upper_edge P Q Z Y A K m i
      hRows hFirst (by omega) (by omega)
    rw [hY9] at hEdge
    exact hEdge
  · intro i hai hir
    have hiK : i < K := Nat.lt_trans (show i < m by omega) hFirst.valid
    exact nongrowing_low_image_ports S P K i hS hNG hiK
      (hSP i hiK) (hFirst.before i (by omega))
  · intro i hai hir
    exact even_previous_back_zero P Q Z Y A K m i hRows hFirst
      (by omega) (by omega) (hEven (i - 1) (by omega))
  · intro i _hai hir
    apply carry_bounded S K hS.2.2.1 i
    have hrK : r < K := Nat.lt_trans hrm hFirst.valid
    omega

#print axioms later_rising_edge_rows
#print axioms every_rising_edge_before_exit_returns


private theorem zero_band_image_ports (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hLow : carry S i = 0) (hNext : carry S (i + 1) = 0) :
    (backCarry S K i = 1 →
      P i = 9 ∧ backCarry S K (i + 1) = 1) ∧
    (backCarry S K i = 0 → P i = 0 → backCarry S K (i + 1) = 0) ∧
    (backCarry S K i = 0 → P i = 2 → backCarry S K (i + 1) = 0) ∧
    (backCarry S K i = 0 → P i = 7 → backCarry S K (i + 1) = 1) ∧
    (backCarry S K i = 0 → P i = 9 → backCarry S K (i + 1) = 1) := by
  rcases h with ⟨_hl, _hn, _hb, hInner, hCases⟩
  rcases hCases with hSmall | hNine | hHigh
  · rcases hSmall with ⟨_hs, _hn, hBack, hImage⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals (intros; omega)
  · rcases hNine.2 with h01 | h10 | h11
    · rcases h01 with ⟨_hl, hInnerOne, _hn, hBack, hImage⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals (intros; omega)
    · have hh := h10.1
      omega
    · have hh := h11.1
      omega
  · have hh := hHigh.2.2.1
    omega

private theorem zero_phase_rows (s t : PrefixCut) (p q z : Nat)
    (hE : UpperEdge s t p q z 9) (hs : s.pBack = 0) (ht : t.pBack = 0) :
    (ReturnPhase s 0 0 1 0 →
      (p = 2 ∧ q = 4 ∧ z = 4 ∧ ReturnPhase t 4 0 0 0) ∨
        (p = 9 ∧ q = 18 ∧ z = 9 ∧ ReturnPhase t 18 1 1 0)) ∧
    (ReturnPhase s 0 0 0 1 →
      p = 9 ∧ q = 18 ∧ z = 9 ∧ ReturnPhase t 18 1 0 1) := by
  rcases hE with ⟨bs, bt, _hp, _hq, _hz, _hy, hNext, _pb,
    hql, hqb, hzl, _hzb, _hyl, _hyb, hpq, hqz, hzy⟩
  rcases bs with ⟨_prev, _pb, sql, sqb, szl, szb, _syl, _syb⟩
  rcases bt with ⟨_prev, _pb, tql, tqb, tzl, tzb, _tyl, _tyb⟩
  refine ⟨?_, ?_⟩
  all_goals
    rintro ⟨hPrev, hQL, hZL, hZB⟩
    unfold ReturnPhase
    omega

private theorem five_zero_obstruction
    (S P Q Z Y : Nat → Nat) (K d : Nat)
    (hStart : ReturnRowCases (samePrefixCut P Q Z Y K d)
      (samePrefixCut P Q Z Y K (d + 1))
      (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)))
    (hEdges : ∀ i, d + 1 ≤ i → i ≤ d + 5 →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, d + 1 ≤ i → i ≤ d + 5 → LowImagePorts S P K i)
    (hPBack : ∀ i, d + 1 ≤ i → i ≤ d + 6 → backCarry P K i = 0)
    (hZero : ∀ i, d + 1 ≤ i → i ≤ d + 6 → carry S i = 0) : False := by
  let C : Nat → PrefixCut := fun n => samePrefixCut P Q Z Y K (d + n)
  let B : Nat → Nat := fun n => backCarry S K (d + n)
  have edge (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
      UpperEdge (C n) (C (n + 1)) (P (d + n)) (Q (d + n)) (Z (d + n)) 9 := by
    simpa only [C, Nat.add_assoc] using hEdges (d + n) (by omega) (by omega)
  have pb (n : Nat) (hn1 : 1 ≤ n) (hn6 : n ≤ 6) : (C n).pBack = 0 := by
    change backCarry P K (d + n) = 0
    exact hPBack _ (by omega) (by omega)
  have image (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
      (B n = 1 → P (d + n) = 9 ∧ B (n + 1) = 1) ∧
      (B n = 0 → P (d + n) = 0 → B (n + 1) = 0) ∧
      (B n = 0 → P (d + n) = 2 → B (n + 1) = 0) ∧
      (B n = 0 → P (d + n) = 7 → B (n + 1) = 1) ∧
      (B n = 0 → P (d + n) = 9 → B (n + 1) = 1) := by
    have hh := zero_band_image_ports S P K (d + n)
      (hImages _ (by omega) (by omega))
      (hZero _ (by omega) (by omega))
      (hZero _ (by omega) (by omega))
    simpa only [B, Nat.add_assoc] using hh
  have phase (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :=
    successor_phase_rows _ _ _ _ _ (edge n hn1 hn5)
      (pb n hn1 (by omega)) (pb (n + 1) (by omega) (by omega))
  have zeroPhase (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :=
    zero_phase_rows _ _ _ _ _ (edge n hn1 hn5)
      (pb n hn1 (by omega)) (pb (n + 1) (by omega) (by omega))
  have failLeft (hPhase : ReturnPhase (C 1) 18 1 1 0) (hB : B 1 = 0) : False := by
    have h1 := (phase 1 (by omega) (by omega)).2.2.1 hPhase
    have b2 := (image 1 (by omega) (by omega)).2.1 hB h1.1
    rcases (zeroPhase 2 (by omega) (by omega)).1 h1.2.2.2 with h2 | h2
    · have b3 := (image 2 (by omega) (by omega)).2.2.1 b2 h2.1
      have h3 := (phase 3 (by omega) (by omega)).1 h2.2.2.2
      have b4 := (image 3 (by omega) (by omega)).2.1 b3 h3.1
      have h4 := (zeroPhase 4 (by omega) (by omega)).2 h3.2.2.2
      have b5 := (image 4 (by omega) (by omega)).2.2.2.2 b4 h4.1
      have p5 := ((image 5 (by omega) (by omega)).1 b5).1
      rcases (phase 5 (by omega) (by omega)).2.2.2 h4.2.2.2 with h5 | h5
      · have hp := h5.1
        omega
      · have hp := h5.1
        omega
    · have b3 := (image 2 (by omega) (by omega)).2.2.2.2 b2 h2.1
      have h3 := (phase 3 (by omega) (by omega)).2.2.1 h2.2.2.2
      have p3 := ((image 3 (by omega) (by omega)).1 b3).1
      have hp := h3.1
      omega
  have failRight (hPhase : ReturnPhase (C 1) 18 1 0 1) (hB : B 1 = 0) : False := by
    rcases (phase 1 (by omega) (by omega)).2.2.2 hPhase with h1 | h1
    · have b2 := (image 1 (by omega) (by omega)).2.1 hB h1.1
      have h2 := (zeroPhase 2 (by omega) (by omega)).2 h1.2.2.2
      have b3 := (image 2 (by omega) (by omega)).2.2.2.2 b2 h2.1
      have p3 := ((image 3 (by omega) (by omega)).1 b3).1
      rcases (phase 3 (by omega) (by omega)).2.2.2 h2.2.2.2 with h3 | h3
      · have hp := h3.1
        omega
      · have hp := h3.1
        omega
    · have b2 := (image 1 (by omega) (by omega)).2.2.2.1 hB h1.1
      have h2 := (phase 2 (by omega) (by omega)).2.1 h1.2.2.2
      have b3 := ((image 2 (by omega) (by omega)).1 b2).2
      have h3 := (phase 3 (by omega) (by omega)).2.2.1 h2.2.2.2
      have p3 := ((image 3 (by omega) (by omega)).1 b3).1
      have hp := h3.1
      omega
  rcases hStart with ⟨_pb, _tpb, _yl, _yb, _tyl, _tyb, h0 | h3 | h4 | h4⟩
  · rcases h0 with ⟨_s, _p, _q, _z, hB, _phase, _qb, hPhase⟩
    have h1 := (phase 1 (by omega) (by omega)).1 hPhase
    have p1 := ((image 1 (by omega) (by omega)).1 hB).1
    have hp := h1.1
    omega
  · rcases h3 with ⟨_s, _p, _q, _z, hB, _phase, _qb, hPhase⟩
    have h1 := (phase 1 (by omega) (by omega)).2.1 hPhase
    have b2 := (image 1 (by omega) (by omega)).2.2.2.2 hB h1.1
    have h2 := (phase 2 (by omega) (by omega)).2.2.1 h1.2.2.2
    have p2 := ((image 2 (by omega) (by omega)).1 b2).1
    have hp := h2.1
    omega
  · rcases h4 with ⟨_s, _p, _q, _z, hB, _prev, _ql, _qb, hPhases⟩
    rcases hPhases with ⟨_zl, _zb, hPhase⟩ | ⟨_zl, _zb, hPhase⟩
    · exact failLeft hPhase hB
    · exact failRight hPhase hB
  · rcases h4 with ⟨_s, _p, _q, _z, hB, _phase, _qb, hPhase⟩
    exact failLeft hPhase hB


/-- The next rise after a return, with the complete intervening zero
segment retained. This is a statement about the true forward carry. -/
def NextSourceRiseAt (S : Nat → Nat) (d a : Nat) : Prop :=
  d < a ∧ (∀ i, d + 1 ≤ i → i ≤ a → carry S i = 0) ∧
    carry S (a + 1) = 1

def SourceReturnGapAlternative (S : Nat → Nat) (r d : Nat) : Prop :=
  r ≤ d + 5 ∨ ∃ a, a ≤ d + 5 ∧ a < r ∧ NextSourceRiseAt S d a

/-- The return rows cannot sustain six consecutive zero carry ports
while all five intervening actual rows remain before the SAME exit. -/
theorem return_rows_reignite
    (S P Q Z Y : Nat → Nat) (K r d : Nat)
    (hStart : ReturnRowCases (samePrefixCut P Q Z Y K d)
      (samePrefixCut P Q Z Y K (d + 1))
      (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)))
    (hDrop : carry S (d + 1) = 0)
    (hEdges : ∀ i, d < i → i < r →
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9)
    (hImages : ∀ i, d < i → i < r → LowImagePorts S P K i)
    (hPBack : ∀ i, d < i → i ≤ r → backCarry P K i = 0)
    (hBits : ∀ i, d + 1 ≤ i → i ≤ r → carry S i ≤ 1) :
    SourceReturnGapAlternative S r d := by
  by_cases hNear : r ≤ d + 5
  · exact Or.inl hNear
  · have hFar : d + 5 < r := by omega
    have hSearch := first_rise_or_zero (carry S) (d + 1) hDrop 5
      (by intro i hdi hi; exact hBits i hdi (by omega))
    rcases hSearch with hZero | hRise
    · exact False.elim (five_zero_obstruction S P Q Z Y K d hStart
        (by intro i hdi hi; exact hEdges i (by omega) (by omega))
        (by intro i hdi hi; exact hImages i (by omega) (by omega))
        (by intro i hdi hi; exact hPBack i (by omega) (by omega))
        (by intro i hdi hi; exact hZero i hdi (by omega)))
    · obtain ⟨a, hda, ha6, hZero, hOne⟩ := hRise
      apply Or.inr
      exact ⟨a, by omega, by omega, by omega, hZero, hOne⟩

/-- SAME q/r continuation after any genuine carry return. Source-zero
reignites immediately; source-three reignites two columns later if that
column is still before r. Every return has the five-column gap alternative. -/
theorem return_to_next_rise
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0) :
    SourceReturnTransition S P Q Z Y K r d ∧
      SourceReturnGapAlternative S r d ∧
      (S d = 0 → d + 1 < r → NextSourceRiseAt S d (d + 1)) ∧
      (S d = 3 → d + 2 < r →
        S (d + 2) = 10 ∧ P (d + 2) = 0 ∧ Q (d + 2) = 0 ∧
        Z (d + 2) = 9 ∧ backCarry S K (d + 3) = 0 ∧
        ReturnPhase (samePrefixCut P Q Z Y K (d + 3)) 0 0 1 0 ∧
        NextSourceRiseAt S d (d + 2)) := by
  have hT := carry_return_transition S P Q Z Y A K m j r q d
    hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hDrop
  have hClass := hRe.1
  have hrm := hClass.2.1
  have hExit := hClass.2.2.1
  have hq4 := hRe.2.1.1
  have hEven : ∀ i, i < r → Q i % 2 = 0 := hRe.2.2.2.2.2.1
  have edge (i : Nat) (hdi : d < i) (hir : i < r) :
      UpperEdge (samePrefixCut P Q Z Y K i)
        (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) 9 := by
    have hy := hExit.before i (by omega) hir
    have he := same_upper_edge P Q Z Y A K m i hRows hFirst
      (by omega) (by omega)
    rw [hy] at he
    exact he
  have image (i : Nat) (hdi : d < i) (hir : i < r) : LowImagePorts S P K i := by
    have hiK : i < K := Nat.lt_trans (show i < m by omega) hFirst.valid
    exact nongrowing_low_image_ports S P K i hS hNG hiK
      (hSP i hiK) (hFirst.before i (by omega))
  have pb (i : Nat) (hdi : d < i) (hir : i ≤ r) : backCarry P K i = 0 := by
    exact even_previous_back_zero P Q Z Y A K m i hRows hFirst
      (by omega) (by omega) (hEven (i - 1) (by omega))
  have bits (i : Nat) (_hdi : d + 1 ≤ i) (hir : i ≤ r) : carry S i ≤ 1 := by
    apply carry_bounded S K hS.2.2.1 i
    have hrK := Nat.lt_trans hrm hFirst.valid
    omega
  have hGap := return_rows_reignite S P Q Z Y K r d hT.1 hDrop edge image pb bits
  refine ⟨hT, hGap, ?_, ?_⟩
  · intro h0 hRoom
    have hn := (hT.2 hRoom).1.2.1 h0
    rcases hn with ⟨_hs, _hp, _hq, _hz, hOne, _back, _phase⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro i hdi hi
      have ix : i = d + 1 := by omega
      rw [ix]
      exact hDrop
    · have ix : d + 1 + 1 = d + 2 := by omega
      rw [ix]
      exact hOne
  · intro h3 hRoom
    have hn := (hT.2 (show d + 1 < r by omega)).1.2.2.1 h3
    rcases hn with ⟨_hs, _hp, _hq, _hz, hZero, hBack, hPhase⟩
    have he := edge (d + 2) (by omega) hRoom
    have ix : d + 2 + 1 = d + 3 := by omega
    rw [ix] at he
    have hStep := (successor_phase_rows _ _ _ _ _ he
      (pb (d + 2) (by omega) (by omega))
      (pb (d + 3) (by omega) (by omega))).2.2.1 hPhase
    have hSource := (zero_source_images S P K (d + 2)
      (image (d + 2) (by omega) hRoom) hZero).1 hBack hStep.1
    rw [ix] at hSource
    refine ⟨hSource.1, hStep.1, hStep.2.1, hStep.2.2.1,
      hSource.2.2, hStep.2.2.2, by omega, ?_, ?_⟩
    · intro i hdi hi
      have hiCases : i = d + 1 ∨ i = d + 2 := by omega
      rcases hiCases with h1 | h2
      · rw [h1]
        exact hDrop
      · rw [h2]
        exact hZero
    · rw [ix]
      exact hSource.2.1


private theorem carry_from_forward_ports (source low : Nat → Nat)
    (h0 : low 0 = 0)
    (hStep : ∀ i, low (i + 1) = (source i + low i) / 10) :
    ∀ i, carry source i = low i := by
  intro i
  induction i with
  | zero =>
      change 0 = low 0
      exact h0.symm
  | succ i ih =>
      change (source i + carry source i) / 10 = low (i + 1)
      rw [ih]
      exact (hStep i).symm

/-- Unbounded repetition of the already frozen four-edge local cycle.
The forward carries are the true carries of the periodic source function.
The reflected ports are not identified with any finite symmetric word. -/
theorem recurrent_local_return_cycle :
    let C : Nat → EarlierCut := fun i =>
      match i % 4 with
      | 0 => witnessCut 0
      | 1 => witnessCut 1
      | 2 => witnessCut 2
      | _ => witnessCut 3
    let source : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 4
      | 1 => 10
      | 2 => 4
      | _ => 0
    let p : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 9
      | 1 => 0
      | 2 => 9
      | _ => 0
    let qcol : Nat → Nat := fun i =>
      match i % 4 with
      | 0 => 18
      | 1 => 0
      | 2 => 18
      | _ => 0
    (∀ i, PrefixInvariant (C i).prefix ∧ PrefixSafe (C i).prefix ∧
      (C i).prefix.previousQ % 2 = 0 ∧
      (C i).prefix.previousQ ≠ 9 ∧ (C i).prefix.pBack = 0) ∧
    (∀ i, EarlierEdge (C i) (C (i + 1)) (source i) (p i) (qcol i) 9 9) ∧
    (∀ i, carry source i = (C i).sourceLow) ∧
    (∀ n, (C (4 * n + 1)).sourceLow = 0 ∧
      (C (4 * n + 2)).sourceLow = 1 ∧
      (C (4 * n + 3)).sourceLow = 0 ∧
      (C (4 * n + 4)).sourceLow = 0 ∧
      (C (4 * n + 5)).sourceLow = 0 ∧
      (C (4 * n + 6)).sourceLow = 1) ∧
    (∀ n, NextSourceRiseAt source (4 * n + 2) (4 * n + 5)) ∧
    (∀ K m, ¬ FirstHighCut p K 3 m) ∧
    ReturnRowCases (witnessCut 2).prefix (witnessCut 3).prefix 4 9 18 9 0 ∧
    ReignitionBeforeRows (witnessCut 1).prefix (witnessCut 2).prefix 10 0 0 9 0 := by
  let C : Nat → EarlierCut := fun i =>
    match i % 4 with
    | 0 => witnessCut 0
    | 1 => witnessCut 1
    | 2 => witnessCut 2
    | _ => witnessCut 3
  let source : Nat → Nat := fun i =>
    match i % 4 with
    | 0 => 4
    | 1 => 10
    | 2 => 4
    | _ => 0
  let p : Nat → Nat := fun i =>
    match i % 4 with
    | 0 => 9
    | 1 => 0
    | 2 => 9
    | _ => 0
  let qcol : Nat → Nat := fun i =>
    match i % 4 with
    | 0 => 18
    | 1 => 0
    | 2 => 18
    | _ => 0
  change
    (∀ i, PrefixInvariant (C i).prefix ∧ PrefixSafe (C i).prefix ∧
      (C i).prefix.previousQ % 2 = 0 ∧
      (C i).prefix.previousQ ≠ 9 ∧ (C i).prefix.pBack = 0) ∧
    (∀ i, EarlierEdge (C i) (C (i + 1)) (source i) (p i) (qcol i) 9 9) ∧
    (∀ i, carry source i = (C i).sourceLow) ∧
    (∀ n, (C (4 * n + 1)).sourceLow = 0 ∧
      (C (4 * n + 2)).sourceLow = 1 ∧
      (C (4 * n + 3)).sourceLow = 0 ∧
      (C (4 * n + 4)).sourceLow = 0 ∧
      (C (4 * n + 5)).sourceLow = 0 ∧
      (C (4 * n + 6)).sourceLow = 1) ∧
    (∀ n, NextSourceRiseAt source (4 * n + 2) (4 * n + 5)) ∧
    (∀ K m, ¬ FirstHighCut p K 3 m) ∧
    ReturnRowCases (witnessCut 2).prefix (witnessCut 3).prefix 4 9 18 9 0 ∧
    ReignitionBeforeRows (witnessCut 1).prefix (witnessCut 2).prefix 10 0 0 9 0
  have hEdges : ∀ i, EarlierEdge (C i) (C (i + 1))
      (source i) (p i) (qcol i) 9 9 := by
    intro i
    have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hh := four_cycle
    dsimp only [C, source, p, qcol]
    rcases hi with h0 | h1 | h2 | h3
    · have hn : (i + 1) % 4 = 1 := by omega
      rw [h0, hn]
      exact hh.1
    · have hn : (i + 1) % 4 = 2 := by omega
      rw [h1, hn]
      exact hh.2.1
    · have hn : (i + 1) % 4 = 3 := by omega
      rw [h2, hn]
      exact hh.2.2.1
    · have hn : (i + 1) % 4 = 0 := by omega
      rw [h3, hn]
      exact hh.2.2.2
  have hCarry : ∀ i, carry source i = (C i).sourceLow :=
    carry_from_forward_ports source (fun i => (C i).sourceLow) rfl
      (by
        intro i
        rcases hEdges i with ⟨_prefix, _source, _sl, _sb, _tl, _tb, hForward, _back, _image⟩
        exact hForward)
  refine ⟨?_, hEdges, hCarry, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hI := witness_prefix_invariants
    dsimp only [C]
    rcases hi with h0 | h1 | h2 | h3
    · rw [h0]
      have hs := witness_even_safe 0
      exact ⟨hI.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    · rw [h1]
      have hs := witness_even_safe 1
      exact ⟨hI.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    · rw [h2]
      have hs := witness_even_safe 2
      exact ⟨hI.2.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    · rw [h3]
      have hs := witness_even_safe 3
      exact ⟨hI.2.2.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  · intro n
    have h1 : (4 * n + 1) % 4 = 1 := by omega
    have h2 : (4 * n + 2) % 4 = 2 := by omega
    have h3 : (4 * n + 3) % 4 = 3 := by omega
    have h4 : (4 * n + 4) % 4 = 0 := by omega
    have h5 : (4 * n + 5) % 4 = 1 := by omega
    have h6 : (4 * n + 6) % 4 = 2 := by omega
    dsimp only [C]
    rw [h1, h2, h3, h4, h5, h6]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro n
    refine ⟨by omega, ?_, ?_⟩
    · intro i hdi hi
      rw [hCarry i]
      have hm : i % 4 = 3 ∨ i % 4 = 0 ∨ i % 4 = 1 := by omega
      dsimp only [C]
      rcases hm with h3 | h0 | h1
      · rw [h3]
        rfl
      · rw [h0]
        rfl
      · rw [h1]
        rfl
    · have ix : 4 * n + 5 + 1 = 4 * n + 6 := by omega
      rw [ix, hCarry (4 * n + 6)]
      have hm : (4 * n + 6) % 4 = 2 := by omega
      dsimp only [C]
      rw [hm]
      rfl
  · intro K m hFirst
    have hp : p m ≤ 9 := by
      dsimp only [p]
      split <;> decide
    have hh := hFirst.large
    omega
  · unfold ReturnRowCases ReturnPhase witnessCut
    decide
  · unfold ReignitionBeforeRows witnessCut
    decide

#print axioms NextSourceRiseAt
#print axioms SourceReturnGapAlternative
#print axioms return_rows_reignite
#print axioms return_to_next_rise
#print axioms recurrent_local_return_cycle

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
