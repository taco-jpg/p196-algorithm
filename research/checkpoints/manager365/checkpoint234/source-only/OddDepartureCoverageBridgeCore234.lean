import P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

/-!
Odd preceding coefficient at the SAME bad-order departure.
The existing PrefixInvariant is consumed; its64-state closure is not reproved.
The finite lemma checks only the512 odd-exit projections of that fixed certificate.
SOURCE_ONLY_UNCOMPILED. No complete-word or original196 countermodel is asserted.
-/
namespace Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

set_option autoImplicit false
set_option Elab.async false

/-- The actual row equations at a departure replace the prefix A=9 equation.
Both current and following cuts retain the true growing-nine obstructions. -/
def DepartureEdge (s t : PrefixCut) (p q z y a : Nat) : Prop :=
  PrefixBounded s ∧ PrefixBounded t ∧
  p ≤ 9 ∧ q ≤ 18 ∧ z ≤ 18 ∧ y ≤ 18 ∧
  PrefixSafe s ∧ PrefixSafe t ∧
  t.previousQ = q ∧
  s.pBack = (p + t.pBack) / 10 ∧
  t.qLow = (q + s.qLow) / 10 ∧ s.qBack = (q + t.qBack) / 10 ∧
  t.zLow = (z + s.zLow) / 10 ∧ s.zBack = (z + t.zBack) / 10 ∧
  t.yLow = (y + s.yLow) / 10 ∧ s.yBack = (y + t.yBack) / 10 ∧
  q + 10 * s.pBack = 2 * p + t.pBack ∧
  z + 10 * (t.qLow + (s.previousQ + s.qBack) / 10) =
    q + s.previousQ + s.qLow + s.qBack ∧
  y + 10 * (t.zLow + s.zBack) = 2 * z + s.zLow + t.zBack ∧
  a + 10 * (t.yLow + s.yBack) = 2 * y + s.yLow + t.yBack ∧
  4 ≤ a ∧ a ≤ 8

def candidateA (s : PrefixCut) (c : PrefixCandidate) : Nat :=
  2 * c.y + s.yLow + c.target.yBack -
    10 * (c.target.yLow + s.yBack)

/-- These are existing certificate entries59 and61, named by full values.
No claim that every departure has an odd preceding coefficient is made. -/
def SelectedOddCut (s : PrefixCut) : Prop :=
  s = (⟨9, 1, 1, 1, 1, 0, 1, 0⟩ : PrefixCut) ∨
  s = (⟨1, 1, 0, 1, 0, 1, 0, 0⟩ : PrefixCut)

private local instance departureDecision :
    ∀ (s t : PrefixCut) (p q z y a : Nat), Decidable (DepartureEdge s t p q z y a) :=
  fun s t p q z y a => by
    unfold DepartureEdge PrefixBounded PrefixSafe
    infer_instance

private local instance selectedDecision : DecidablePred SelectedOddCut :=
  fun s => by
    unfold SelectedOddCut
    infer_instance

private theorem prefix_odd_back
    (s : PrefixCut) (hI : PrefixInvariant s) (hOdd : s.previousQ % 2 = 1) :
    s.pBack = 1 := by
  obtain ⟨i, rfl⟩ := hI
  revert hOdd
  revert i
  set_option maxRecDepth 20000 in
    decide +kernel

/-- A new finite projection of the held certificate, not another closure proof.
All candidate equalities remain in DepartureEdge; truncated subtraction is
never substituted for an unchecked row equation. -/
private theorem finite_odd_departures
    (s : PrefixCut) (hI : PrefixInvariant s) :
    ∀ (bq bz byp : Fin 2),
      let c := prefixCandidate s 9 1 bq.val bz.val byp.val
      s.previousQ % 2 = 1 →
      DepartureEdge s c.target 9 c.q c.z c.y (candidateA s c) →
      SelectedOddCut s := by
  obtain ⟨i, rfl⟩ := hI
  revert i
  set_option maxRecDepth 20000 in
    decide +kernel

private theorem candidate_of_departure
    (s t : PrefixCut) (p q z y a : Nat)
    (h : DepartureEdge s t p q z y a) :
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).target = t ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).q = q ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).z = z ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).y = y := by
  rcases h with ⟨_hs, _ht, _hp, _hq, _hz, _hy, _hSafe, _hSafeNext, hprev,
    _hpb, hql, _hqb, hzl, _hzb, hyl, _hyb, hpq, hqz, hzy, _hya,
    _hLower, _hUpper⟩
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

theorem odd_departure_profiles
    (s t : PrefixCut) (p q z y a : Nat)
    (hI : PrefixInvariant s) (hEdge : DepartureEdge s t p q z y a)
    (hOdd : s.previousQ % 2 = 1) (hQ : q = 9) :
    SelectedOddCut s := by
  have hBack := prefix_odd_back s hI hOdd
  have hCopy := hEdge
  rcases hCopy with ⟨_hs, ht, hp, _hq, _hz, _hy, _hSafe, _hSafeNext,
    _hprev, _hpb, _hql, _hqb, _hzl, _hzb, _hyl, _hyb, hpq,
    _hqz, _hzy, hya, _hLower, _hUpper⟩
  rcases ht with ⟨_htprev, hbp, _htql, hbq, _htzl, hbz, _htyl, hby⟩
  have hPNine : p = 9 := by omega
  have hNextBack : t.pBack = 1 := by omega
  have hEdgeNine : DepartureEdge s t 9 q z y a := by
    simpa only [hPNine] using hEdge
  have hCandidate := candidate_of_departure s t 9 q z y a hEdgeNine
  rw [hNextBack] at hCandidate
  have hA :
      candidateA s (prefixCandidate s 9 1 t.qBack t.zBack t.yBack) = a := by
    unfold candidateA
    rw [hCandidate.1, hCandidate.2.2.2]
    omega
  have hFinite := finite_odd_departures s hI
    ⟨t.qBack, by omega⟩ ⟨t.zBack, by omega⟩ ⟨t.yBack, by omega⟩
  dsimp only at hFinite
  rw [hA, hCandidate.1, hCandidate.2.1, hCandidate.2.2.1,
    hCandidate.2.2.2] at hFinite
  exact hFinite hOdd hEdgeNine

private theorem physical_bounded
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

private theorem physical_safe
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

private theorem physical_departure_edge
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hPL : carry P i = 0) (hPLNext : carry P (i + 1) = 0)
    (hSmall : P i ≤ 9) (hLower : 4 ≤ A i) (hUpper : A i ≤ 8) :
    DepartureEdge (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) (A i) := by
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
  rw [hR.ya_columns i (by omega)] at hya
  refine ⟨physical_bounded P Q Z Y A K i hR hi0 (by omega),
    physical_bounded P Q Z Y A K (i + 1) hR (by omega) (by omega),
    hSmall, hR.w_admissible.2.2.1 i hi,
    hR.z_admissible.2.2.1 i (by omega), hR.y_admissible.2.2.1 i (by omega),
    physical_safe P Q Z Y A K i hR hi0 (by omega),
    physical_safe P Q Z Y A K (i + 1) hR (by omega) (by omega),
    ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_, hpq', hqz, ?_, ?_, hLower, hUpper⟩
  · simp only [samePrefixCut, Nat.add_sub_cancel]
  · simpa only [samePrefixCut, ixP] using tp.2
  · simpa only [samePrefixCut, ixP] using tq.2
  · simpa only [samePrefixCut, ixZ] using tz.2
  · simpa only [samePrefixCut, ixZ] using ty.2
  · simpa only [samePrefixCut, ixZ] using hzy
  · simpa only [samePrefixCut, ixZ] using hya

/-- Coverage of the ODD previous-coefficient subcase of j<m.
The missing even subcase is explicit; m<=j is not a conclusion. -/
theorem bad_order_odd_departure_profiles
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8)
    (hOdd : Q (j - 1) % 2 = 1) :
    SelectedOddCut (samePrefixCut P Q Z Y K j) := by
  have hQ := first_high_odd_locks_suffix P Q Z Y A K 3 m (j - 1) j
    hR hFirst (by omega) hOdd (by omega) hBad
  have hE := physical_departure_edge P Q Z Y A K j hR
    (by omega) (by have hValid := hFirst.valid; omega)
    (hFirst.low_carries j (by omega))
    (hFirst.low_carries (j + 1) (by omega))
    (hFirst.before j hBad) hLower hUpper
  exact odd_departure_profiles
    (samePrefixCut P Q Z Y K j) (samePrefixCut P Q Z Y K (j + 1))
    (P j) (Q j) (Z j) (Y j) (A j) hInvariant hE hOdd hQ


/-- Public exact candidate equations for further parity cases.
This exposes the already held derivation without changing its premises. -/
theorem departure_candidate_equations
    (s t : PrefixCut) (p q z y a : Nat)
    (h : DepartureEdge s t p q z y a) :
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).target = t ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).q = q ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).z = z ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).y = y := by
  exact candidate_of_departure s t p q z y a h

/-- Public SAME-row departure edge. All actual room, carry, and
coefficient bounds are explicit and unchanged from the private helper. -/
theorem same_departure_edge
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hPL : carry P i = 0) (hPLNext : carry P (i + 1) = 0)
    (hSmall : P i ≤ 9) (hLower : 4 ≤ A i) (hUpper : A i ≤ 8) :
    DepartureEdge (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) (A i) := by
  exact physical_departure_edge P Q Z Y A K i hR hi0 hi hPL hPLNext hSmall hLower hUpper

#print axioms departure_candidate_equations
#print axioms same_departure_edge

#print axioms DepartureEdge
#print axioms candidateA
#print axioms SelectedOddCut
#print axioms odd_departure_profiles
#print axioms bad_order_odd_departure_profiles

end Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore
