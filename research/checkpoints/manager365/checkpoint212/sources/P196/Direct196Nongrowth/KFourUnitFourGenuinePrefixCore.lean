import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore
import P196.Direct196Nongrowth.KFourGrowingNineHighObstruction
import P196.Direct196Nongrowth.KFourGrowingNineLowObstruction

/-!
A finite inductive certificate for the SAME prefix before the first
high P coefficient. The initial cut is the retained zero-third cut.
Every column in the interval has A=9. The certificate is uniform in
the interval length and keeps all reflected bits.
SOURCE_ONLY_UNCOMPILED. The finite proof terms below have not been
compiled or replayed; no original196 occurrence or whole K4 closure
is asserted.
-/
namespace Direct196Nongrowth.KFourUnitFourGenuinePrefixCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

set_option autoImplicit false
set_option Elab.async false

structure PrefixCut where
  previousQ : Nat
  pBack : Nat
  qLow : Nat
  qBack : Nat
  zLow : Nat
  zBack : Nat
  yLow : Nat
  yBack : Nat
deriving DecidableEq

def PrefixBounded (s : PrefixCut) : Prop :=
  s.previousQ ≤ 18 ∧ s.pBack ≤ 1 ∧
  s.qLow ≤ 1 ∧ s.qBack ≤ 1 ∧ s.zLow ≤ 1 ∧
  s.zBack ≤ 1 ∧ s.yLow ≤ 1 ∧ s.yBack ≤ 1

def PrefixSafe (s : PrefixCut) : Prop :=
  ¬ (s.previousQ = 9 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
    s.zLow = 1 ∧ s.zBack = 1) ∧
  ¬ (s.previousQ = 9 ∧ s.qLow = 1 ∧ s.qBack = 0 ∧
    s.zLow = 0 ∧ s.zBack = 0)

/-- P has low carry zero at both cuts. Every displayed subtraction in
the executable candidate is checked again by these exact equalities. -/
def PrefixEdge (s t : PrefixCut) (p q z y : Nat) : Prop :=
  PrefixBounded s ∧ PrefixBounded t ∧
  p ≤ 9 ∧ q ≤ 18 ∧ z ≤ 18 ∧ y ≤ 18 ∧ PrefixSafe s ∧
  t.previousQ = q ∧
  s.pBack = (p + t.pBack) / 10 ∧
  t.qLow = (q + s.qLow) / 10 ∧ s.qBack = (q + t.qBack) / 10 ∧
  t.zLow = (z + s.zLow) / 10 ∧ s.zBack = (z + t.zBack) / 10 ∧
  t.yLow = (y + s.yLow) / 10 ∧ s.yBack = (y + t.yBack) / 10 ∧
  q + 10 * s.pBack = 2 * p + t.pBack ∧
  z + 10 * (t.qLow + (s.previousQ + s.qBack) / 10) =
    q + s.previousQ + s.qLow + s.qBack ∧
  y + 10 * (t.zLow + s.zBack) = 2 * z + s.zLow + t.zBack ∧
  9 + 10 * (t.yLow + s.yBack) = 2 * y + s.yLow + t.yBack

structure PrefixCandidate where
  target : PrefixCut
  q : Nat
  z : Nat
  y : Nat
deriving DecidableEq

def prefixCandidate (s : PrefixCut) (p bp bq bz byp : Nat) : PrefixCandidate :=
  let q := 2 * p + bp - 10 * s.pBack
  let ql := (q + s.qLow) / 10
  let z := q + s.previousQ + s.qLow + s.qBack -
    10 * (ql + (s.previousQ + s.qBack) / 10)
  let zl := (z + s.zLow) / 10
  let y := 2 * z + s.zLow + bz - 10 * (zl + s.zBack)
  let yl := (y + s.yLow) / 10
  ⟨⟨q, bp, ql, bq, zl, bz, yl, byp⟩, q, z, y⟩

/-- The complete 64-state closure certificate; no state represents a
claim of full reflected-word or orbit realizability. -/
private def certificateCut (i : Fin 64) : PrefixCut :=
  match i.val with
  | 0 => ⟨0, 0, 0, 0, 1, 0, 0, 1⟩
  | 1 => ⟨0, 0, 0, 1, 1, 0, 0, 1⟩
  | 2 => ⟨4, 0, 0, 0, 0, 0, 0, 1⟩
  | 3 => ⟨4, 0, 0, 1, 0, 0, 0, 1⟩
  | 4 => ⟨6, 0, 0, 0, 0, 1, 1, 1⟩
  | 5 => ⟨6, 0, 0, 1, 0, 1, 1, 1⟩
  | 6 => ⟨9, 1, 0, 0, 1, 0, 0, 1⟩
  | 7 => ⟨13, 1, 1, 0, 0, 0, 0, 1⟩
  | 8 => ⟨13, 1, 1, 1, 0, 0, 0, 1⟩
  | 9 => ⟨15, 1, 1, 0, 0, 1, 1, 1⟩
  | 10 => ⟨15, 1, 1, 1, 0, 1, 1, 1⟩
  | 11 => ⟨18, 0, 1, 0, 1, 0, 0, 1⟩
  | 12 => ⟨18, 0, 1, 1, 1, 0, 0, 1⟩
  | 13 => ⟨0, 0, 0, 0, 0, 1, 0, 1⟩
  | 14 => ⟨0, 0, 0, 1, 0, 1, 0, 1⟩
  | 15 => ⟨3, 1, 0, 0, 0, 0, 1, 1⟩
  | 16 => ⟨3, 1, 0, 1, 0, 0, 1, 1⟩
  | 17 => ⟨12, 0, 1, 0, 0, 0, 1, 1⟩
  | 18 => ⟨12, 0, 1, 1, 0, 0, 1, 1⟩
  | 19 => ⟨9, 1, 1, 1, 0, 1, 0, 1⟩
  | 20 => ⟨9, 1, 1, 1, 1, 0, 0, 1⟩
  | 21 => ⟨9, 1, 0, 0, 0, 1, 0, 1⟩
  | 22 => ⟨18, 0, 1, 0, 0, 1, 0, 1⟩
  | 23 => ⟨18, 0, 1, 1, 0, 1, 0, 1⟩
  | 24 => ⟨4, 0, 0, 0, 0, 0, 1, 0⟩
  | 25 => ⟨4, 0, 0, 1, 0, 0, 1, 0⟩
  | 26 => ⟨13, 1, 1, 0, 0, 0, 1, 0⟩
  | 27 => ⟨13, 1, 1, 1, 0, 0, 1, 0⟩
  | 28 => ⟨5, 1, 0, 0, 1, 1, 0, 1⟩
  | 29 => ⟨5, 1, 0, 1, 1, 1, 0, 1⟩
  | 30 => ⟨8, 0, 0, 0, 1, 0, 1, 1⟩
  | 31 => ⟨8, 0, 0, 1, 1, 0, 1, 1⟩
  | 32 => ⟨14, 0, 1, 0, 1, 1, 0, 1⟩
  | 33 => ⟨14, 0, 1, 1, 1, 1, 0, 1⟩
  | 34 => ⟨17, 1, 1, 0, 1, 0, 1, 1⟩
  | 35 => ⟨17, 1, 1, 1, 1, 0, 1, 1⟩
  | 36 => ⟨0, 0, 0, 0, 0, 1, 1, 0⟩
  | 37 => ⟨0, 0, 0, 1, 0, 1, 1, 0⟩
  | 38 => ⟨9, 1, 1, 1, 0, 1, 1, 0⟩
  | 39 => ⟨9, 1, 0, 0, 0, 1, 1, 0⟩
  | 40 => ⟨18, 0, 1, 0, 0, 1, 1, 0⟩
  | 41 => ⟨18, 0, 1, 1, 0, 1, 1, 0⟩
  | 42 => ⟨3, 1, 0, 0, 1, 0, 0, 0⟩
  | 43 => ⟨3, 1, 0, 1, 1, 0, 0, 0⟩
  | 44 => ⟨5, 1, 0, 0, 1, 1, 1, 0⟩
  | 45 => ⟨5, 1, 0, 1, 1, 1, 1, 0⟩
  | 46 => ⟨12, 0, 1, 0, 1, 0, 0, 0⟩
  | 47 => ⟨12, 0, 1, 1, 1, 0, 0, 0⟩
  | 48 => ⟨14, 0, 1, 0, 1, 1, 1, 0⟩
  | 49 => ⟨14, 0, 1, 1, 1, 1, 1, 0⟩
  | 50 => ⟨9, 1, 0, 0, 1, 0, 1, 0⟩
  | 51 => ⟨6, 0, 0, 0, 1, 1, 0, 0⟩
  | 52 => ⟨6, 0, 0, 1, 1, 1, 0, 0⟩
  | 53 => ⟨15, 1, 1, 0, 1, 1, 0, 0⟩
  | 54 => ⟨15, 1, 1, 1, 1, 1, 0, 0⟩
  | 55 => ⟨18, 0, 1, 0, 1, 0, 1, 0⟩
  | 56 => ⟨18, 0, 1, 1, 1, 0, 1, 0⟩
  | 57 => ⟨0, 0, 0, 0, 1, 0, 1, 0⟩
  | 58 => ⟨0, 0, 0, 1, 1, 0, 1, 0⟩
  | 59 => ⟨9, 1, 1, 1, 1, 0, 1, 0⟩
  | 60 => ⟨1, 1, 0, 0, 0, 1, 0, 0⟩
  | 61 => ⟨1, 1, 0, 1, 0, 1, 0, 0⟩
  | 62 => ⟨10, 0, 1, 0, 0, 1, 0, 0⟩
  | 63 => ⟨10, 0, 1, 1, 0, 1, 0, 0⟩

  | _ => ⟨0, 0, 0, 0, 1, 0, 0, 1⟩

def PrefixInvariant (s : PrefixCut) : Prop :=
  ∃ i : Fin 64, s = certificateCut i

private theorem certificate_closed :
    ∀ (i : Fin 64) (p : Fin 10) (bp bq bz byp : Fin 2),
      let c := prefixCandidate (certificateCut i) p.val bp.val bq.val bz.val byp.val
      PrefixEdge (certificateCut i) c.target p.val c.q c.z c.y →
        PrefixInvariant c.target := by
  letI : DecidablePred PrefixBounded := fun s => by
    unfold PrefixBounded
    infer_instance
  letI : DecidablePred PrefixSafe := fun s => by
    unfold PrefixSafe
    infer_instance
  letI : ∀ (s t : PrefixCut) (p q z y : Nat),
      Decidable (PrefixEdge s t p q z y) := fun s t p q z y => by
    unfold PrefixEdge
    infer_instance
  letI : DecidablePred PrefixInvariant := fun s => by
    unfold PrefixInvariant
    infer_instance
  decide +kernel

private theorem certificate_previous_nine :
    ∀ i : Fin 64, (certificateCut i).previousQ = 9 →
      (certificateCut i).qLow = (certificateCut i).qBack := by
  decide +kernel

private theorem certificate_initial (b : Nat) (hb : b ≤ 1) :
    PrefixInvariant ⟨0, 0, 0, b, 1, 0, 0, 1⟩ := by
  have hc : b = 0 ∨ b = 1 := by omega
  rcases hc with rfl | rfl
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩

private theorem candidate_of_edge
    (s t : PrefixCut) (p q z y : Nat) (h : PrefixEdge s t p q z y) :
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).target = t ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).q = q ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).z = z ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).y = y := by
  rcases h with ⟨_hs, _ht, _hp, _hq, _hz, _hy, _hSafe, hprev,
    _hpb, hql, _hqb, hzl, _hzb, hyl, _hyb, hpq, hqz, hzy, _hya⟩
  have eqQ : 2 * p + t.pBack - 10 * s.pBack = q := by omega
  have eqZ : q + s.previousQ + s.qLow + s.qBack -
      10 * ((q + s.qLow) / 10 + (s.previousQ + s.qBack) / 10) = z := by
    rw [← hql]
    omega
  have eqY : 2 * z + s.zLow + t.zBack -
      10 * ((z + s.zLow) / 10 + s.zBack) = y := by
    rw [← hzl]
    omega
  have hCandidate :
      prefixCandidate s p t.pBack t.qBack t.zBack t.yBack =
        ⟨⟨q, t.pBack, (q + s.qLow) / 10, t.qBack,
            (z + s.zLow) / 10, t.zBack, (y + s.yLow) / 10, t.yBack⟩,
          q, z, y⟩ := by
    simp only [prefixCandidate, eqQ, eqZ, eqY]
  have hTarget :
      (⟨q, t.pBack, (q + s.qLow) / 10, t.qBack,
        (z + s.zLow) / 10, t.zBack, (y + s.yLow) / 10, t.yBack⟩ : PrefixCut) = t := by
    rw [← hql, ← hzl, ← hyl, ← hprev] <;> cases t <;> rfl
  rw [hCandidate]
  exact ⟨hTarget, rfl, rfl, rfl⟩

/-- Arbitrary positive-length closure of the exact finite relation. -/
theorem prefix_invariant_step
    (s t : PrefixCut) (p q z y : Nat)
    (hI : PrefixInvariant s) (hE : PrefixEdge s t p q z y) :
    PrefixInvariant t := by
  obtain ⟨i, rfl⟩ := hI
  have ht := hE.2.1
  have hp := hE.2.2.1
  rcases ht with ⟨_htprev, hbp, _hbql, hbq, _hbzl, hbz, _hbyl, hby⟩
  have hp10 : p < 10 := by omega
  have hbp2 : t.pBack < 2 := by omega
  have hbq2 : t.qBack < 2 := by omega
  have hbz2 : t.zBack < 2 := by omega
  have hby2 : t.yBack < 2 := by omega
  have hEq := candidate_of_edge (certificateCut i) t p q z y hE
  have hFinite := certificate_closed i ⟨p, hp10⟩ ⟨t.pBack, hbp2⟩
    ⟨t.qBack, hbq2⟩ ⟨t.zBack, hbz2⟩ ⟨t.yBack, hby2⟩
  dsimp only at hFinite
  rw [hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2] at hFinite
  exact hFinite hE

private theorem equal_nine_edge_impossible
    (s t : PrefixCut) (p q z y : Nat)
    (hE : PrefixEdge s t p q z y)
    (hPrev : s.previousQ = 9) (hQ : q = 9)
    (hEqual : s.qLow = s.qBack) : False := by
  rcases hE with ⟨hs, ht, _hp, _hq, _hz, _hy, _hSafe, _hprev,
    _hpb, hql, _hqb, hzl, hzb, hyl, hyb, _hpq, hqz, hzy, hya⟩
  rcases hs with ⟨_hsPrev, _hsp, hsql, _hsqb, hszl, _hszb, hsyl, _hsyb⟩
  rcases ht with ⟨_htPrev, _htp, _htql, _htqb, _htzl, htzb, _htyl, htyb⟩
  have hc : s.qLow = 0 ∨ s.qLow = 1 := by omega
  rcases hc with hc | hc
  · have hqb : s.qBack = 0 := by omega
    have hql0 : t.qLow = 0 := by omega
    have hz18 : z = 18 := by
      rw [hPrev, hQ, hc, hqb, hql0] at hqz
      omega
    have hzb1 : s.zBack = 1 := by omega
    have hzl1 : t.zLow = 1 := by omega
    have hy16 : 16 ≤ y := by omega
    have hyb1 : s.yBack = 1 := by omega
    have hyl1 : t.yLow = 1 := by omega
    omega
  · have hqb : s.qBack = 1 := by omega
    have hql1 : t.qLow = 1 := by omega
    have hz0 : z = 0 := by
      rw [hPrev, hQ, hc, hqb, hql1] at hqz
      omega
    have hzb0 : s.zBack = 0 := by omega
    have hzl0 : t.zLow = 0 := by omega
    have hy2 : y ≤ 2 := by omega
    have hyb0 : s.yBack = 0 := by omega
    have hyl0 : t.yLow = 0 := by omega
    omega

/-- The certificate excludes an adjacent Q-nine pair, not a whole orbit. -/
theorem prefix_invariant_no_double_nine
    (s t : PrefixCut) (p q z y : Nat)
    (hI : PrefixInvariant s) (hE : PrefixEdge s t p q z y) :
    ¬ (s.previousQ = 9 ∧ q = 9) := by
  intro hBoth
  obtain ⟨i, hi⟩ := hI
  have hSame : s.qLow = s.qBack := by
    rw [hi]
    apply certificate_previous_nine i
    simpa only [← hi] using hBoth.1
  exact equal_nine_edge_impossible s t p q z y hE hBoth.1 hBoth.2 hSame

def samePrefixCut (P Q Z Y : Nat → Nat) (K i : Nat) : PrefixCut :=
  ⟨Q (i - 1), carry P (K - i), carry Q i, carry Q (K - i),
    carry Z i, carry Z (K + 1 - i),
    carry Y i, carry Y (K + 1 - i)⟩

structure PrefixInitial (P Q Z Y : Nat → Nat) (K a : Nat) : Prop where
  previousQ : Q (a - 1) = 0
  p_back : carry P (K - a) = 0
  q_low : carry Q a = 0
  z_low : carry Z a = 1
  z_back : carry Z (K + 1 - a) = 0
  y_low : carry Y a = 0
  y_back : carry Y (K + 1 - a) = 1

private theorem same_prefix_bounded
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i ≤ K) :
    PrefixBounded (samePrefixCut P Q Z Y K i) := by
  refine ⟨hR.w_admissible.2.2.1 (i - 1) (by omega),
    carry_bounded P K hR.p_admissible.2.2.1 (K - i) (by omega),
    carry_bounded Q K hR.w_admissible.2.2.1 i hi,
    carry_bounded Q K hR.w_admissible.2.2.1 (K - i) (by omega),
    carry_bounded Z (K + 1) hR.z_admissible.2.2.1 i (by omega),
    carry_bounded Z (K + 1) hR.z_admissible.2.2.1 (K + 1 - i) (by omega),
    carry_bounded Y (K + 1) hR.y_admissible.2.2.1 i (by omega),
    carry_bounded Y (K + 1) hR.y_admissible.2.2.1 (K + 1 - i) (by omega)⟩

private theorem same_prefix_safe
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i ≤ K) :
    PrefixSafe (samePrefixCut P Q Z Y K i) := by
  constructor
  · rintro ⟨hp, hl, hb, hzl, hzb⟩
    exact Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
      Q Z K i hR.w_admissible hR.z_admissible hR.w_growth hR.wz_columns
      hi0 hi ⟨hp, hl, hb, hzl, hzb⟩
  · rintro ⟨hp, hl, hb, hzl, hzb⟩
    exact Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible
      Q Z K i hR.w_admissible hR.z_admissible hR.w_growth hR.wz_columns
      hi0 hi ⟨hp, hl, hb, hzl, hzb⟩

/-- All four joins and all seven true reflected/low ports come from the
same physical rows. No scalar edge is substituted for an actual edge. -/
theorem same_prefix_edge
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hPL : carry P i = 0) (hPLNext : carry P (i + 1) = 0)
    (hSmall : P i ≤ 9) (hNine : A i = 9) :
    PrefixEdge (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) := by
  have tp := folded_carry_transition P K i hi hR.p_admissible.2.2.2.1
  have tq := folded_carry_transition Q K i hi hR.w_admissible.2.2.2.1
  have tz := folded_carry_transition Z (K + 1) i (by omega) hR.z_admissible.2.2.2.1
  have ty := folded_carry_transition Y (K + 1) i (by omega) hR.y_admissible.2.2.2.1
  have ixP : K - (i + 1) = K - 1 - i := by omega
  have ixZ : K + 1 - (i + 1) = K + 1 - 1 - i := by omega
  have hpq := next_column_no_overflow P K i hi
    hR.p_admissible.2.2.2.1 hR.p_nongrowth
  rw [hR.pw_columns i hi, hPL, hPLNext] at hpq
  have hpq' : Q i + 10 * carry P (K - i) =
      2 * P i + carry P (K - (i + 1)) := by
    simpa only [ixP, Nat.zero_add, Nat.add_zero] using hpq
  have tqprev := (folded_carry_transition Q K (i - 1)
    (by omega) hR.w_admissible.2.2.2.1).2
  have ixPrevOuter : K - (i - 1) = K - i + 1 := by omega
  have ixPrevInner : K - 1 - (i - 1) = K - i := by omega
  rw [ixPrevOuter, ixPrevInner] at tqprev
  have hqz := next_column_overflow_interior Q K i hi0 hi
    hR.w_admissible.2.2.2.1 hR.w_growth
  rw [hR.wz_columns i (by omega), tqprev] at hqz
  have hzy := next_column_no_overflow Z (K + 1) i (by omega)
    hR.z_admissible.2.2.2.1 hR.z_nongrowth
  rw [hR.zy_columns i (by omega)] at hzy
  have hya := next_column_no_overflow Y (K + 1) i (by omega)
    hR.y_admissible.2.2.2.1 hR.y_nongrowth
  rw [hR.ya_columns i (by omega), hNine] at hya
  refine ⟨same_prefix_bounded P Q Z Y A K i hR hi0 (by omega),
    same_prefix_bounded P Q Z Y A K (i + 1) hR (by omega) (by omega),
    hSmall, hR.w_admissible.2.2.1 i hi,
    hR.z_admissible.2.2.1 i (by omega),
    hR.y_admissible.2.2.1 i (by omega),
    same_prefix_safe P Q Z Y A K i hR hi0 (by omega),
    ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_, hpq', hqz, ?_, ?_⟩
  · simp only [samePrefixCut, Nat.add_sub_cancel]
  · simpa only [samePrefixCut, ixP] using tp.2
  · simpa only [samePrefixCut, ixP] using tq.2
  · simpa only [samePrefixCut, ixZ] using tz.2
  · simpa only [samePrefixCut, ixZ] using ty.2
  · simpa only [samePrefixCut, ixZ] using hzy
  · simpa only [samePrefixCut, ixZ] using hya

/-- Arbitrary-length propagation from the actual zero-third cut up to
the internally derived first high. The A-nine band is inherited. -/
theorem first_high_prefix_invariant
    (P Q Z Y A : Nat → Nat) (K m : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < m → A i = 9) :
    ∀ i, 3 ≤ i → i ≤ m → PrefixInvariant (samePrefixCut P Q Z Y K i) := by
  have hBase : PrefixInvariant (samePrefixCut P Q Z Y K 3) := by
    have hb := carry_bounded Q K hR.w_admissible.2.2.1 (K - 3) (by omega)
    simpa only [samePrefixCut, hInitial.previousQ, hInitial.p_back,
      hInitial.q_low, hInitial.z_low, hInitial.z_back,
      hInitial.y_low, hInitial.y_back] using certificate_initial (carry Q (K - 3)) hb
  have hWalk : ∀ n, 3 + n ≤ m →
      PrefixInvariant (samePrefixCut P Q Z Y K (3 + n)) := by
    intro n
    induction n with
    | zero =>
        intro _hRoom
        simpa only [Nat.add_zero] using hBase
    | succ n ih =>
        intro hRoom
        have hPrev := ih (by omega)
        have hEdge := same_prefix_edge P Q Z Y A K (3 + n) hR
          (by omega) (by have hm := hFirst.valid; omega)
          (hFirst.low_carries (3 + n) (by omega))
          (hFirst.low_carries (3 + n + 1) (by omega))
          (hFirst.before (3 + n) (by omega)) (hBand (3 + n) (by omega) (by omega))
        have hNext := prefix_invariant_step
          (samePrefixCut P Q Z Y K (3 + n))
          (samePrefixCut P Q Z Y K (3 + n + 1))
          (P (3 + n)) (Q (3 + n)) (Z (3 + n)) (Y (3 + n)) hPrev hEdge
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hNext
  intro i hi him
  have hIndex : 3 + (i - 3) = i := by omega
  have h := hWalk (i - 3) (by omega)
  simpa only [hIndex] using h

/-- The retained A-nine prefix excludes both Q nines immediately before
the first high. This does not require P m=14 or a selected inner bit. -/
theorem first_high_preceding_pair_impossible
    (P Q Z Y A : Nat → Nat) (K m : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < m → A i = 9) :
    ¬ (Q (m - 2) = 9 ∧ Q (m - 1) = 9) := by
  intro hBoth
  have hm3 := hFirst.start
  by_cases hm : m = 3
  · have hQ2 : Q 2 = 0 := by simpa only [Nat.reduceSub] using hInitial.previousQ
    have hQ9 : Q 2 = 9 := by simpa only [hm, Nat.reduceSub] using hBoth.2
    omega
  · have hi3 : 3 ≤ m - 1 := by omega
    have hi : m - 1 < K := by have hmK := hFirst.valid; omega
    have hI := first_high_prefix_invariant P Q Z Y A K m hR hFirst
      hInitial hBand (m - 1) hi3 (by omega)
    have hE := same_prefix_edge P Q Z Y A K (m - 1) hR (by omega) hi
      (hFirst.low_carries (m - 1) (by omega))
      (hFirst.low_carries (m - 1 + 1) (by omega))
      (hFirst.before (m - 1) (by omega)) (hBand (m - 1) hi3 (by omega))
    have hNo := prefix_invariant_no_double_nine
      (samePrefixCut P Q Z Y K (m - 1)) (samePrefixCut P Q Z Y K (m - 1 + 1))
      (P (m - 1)) (Q (m - 1)) (Z (m - 1)) (Y (m - 1)) hI hE
    have hIndex : m - 1 - 1 = m - 2 := by omega
    apply hNo
    exact ⟨by simpa only [samePrefixCut, hIndex] using hBoth.1, hBoth.2⟩

#print axioms PrefixCut
#print axioms PrefixBounded
#print axioms PrefixSafe
#print axioms PrefixEdge
#print axioms PrefixCandidate
#print axioms prefixCandidate
#print axioms PrefixInvariant
#print axioms samePrefixCut
#print axioms PrefixInitial
#print axioms prefix_invariant_step
#print axioms prefix_invariant_no_double_nine
#print axioms same_prefix_edge
#print axioms first_high_prefix_invariant
#print axioms first_high_preceding_pair_impossible

end Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
