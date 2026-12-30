import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore

/-!
The actual first-high cell immediately after the SAME large-Z departure.
The equality boundary is handled by the full P/Q/Z/Y/A equations.
No pre-high bound on P at that next cell is used.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore

set_option autoImplicit false
set_option Elab.async false

/-- Correlated current/first-high rows at the genuine equality boundary.
The future reflected Q bit is not fixed by this statement. -/
def EightFirstHighBoundaryRows (P Q Z Y A : Nat → Nat) (K i : Nat) : Prop :=
  Z (i + 1) = 9 ∧ Y (i + 1) = 9 ∧ A (i + 1) = 9 ∧
  P i = 8 ∧ Q i = 17 ∧ Z i = 17 ∧ Y i = 14 ∧ A i = 8 ∧
  carry P (i + 1) = 0 ∧ backCarry P K (i + 1) = 1 ∧
  carry P (i + 1 + 1) = 1 ∧
  carry Q (i + 1) = 1 ∧ carry Z (i + 1) = 1 ∧ carry Y (i + 1) = 1 ∧
  backCarry Z (K + 1) (i + 1) = 0 ∧
  backCarry Y (K + 1) (i + 1) = 0 ∧
  carry Z (i + 1 + 1) = 1 ∧ backCarry Z (K + 1) (i + 1 + 1) = 0 ∧
  carry Y (i + 1 + 1) = 1 ∧ backCarry Y (K + 1) (i + 1 + 1) = 0 ∧
  2 * (i + 1) + 1 < K ∧
  ((P (i + 1) = 10 ∧ Q (i + 1) = 1 ∧
      backCarry P K (i + 1 + 1) = 1 ∧
      carry Q (i + 1 + 1) = 0 ∧ backCarry Q K (i + 1) = 0) ∨
    (P (i + 1) = 15 ∧ Q (i + 1) = 10 ∧
      backCarry P K (i + 1 + 1) = 0 ∧
      carry Q (i + 1 + 1) = 1 ∧ backCarry Q K (i + 1) = 1))

private theorem first_high_current_scalar
    (s t : PrefixCut) (p q z y a : Nat)
    (h : EndpointUpperRows s t p q z y a)
    (ha : a = 8) (hNextP : t.pBack = 1) :
    p = 8 ∧ q = 17 ∧ z = 17 ∧ y = 14 ∧ s.qBack = 1 ∧
      t.qLow = 1 ∧ t.zLow = 1 ∧ t.zBack = 0 ∧
      t.yLow = 1 ∧ t.yBack = 0 := by
  rcases h with ⟨_edge, _previous, _pBack, _qLow, _zLow, _zBack,
    _yLow, _yBack, hzLow, hyLow, hPQ, hYA⟩
  rcases hYA with hTwelve | hThirteen | hFourteen
  · rcases hTwelve with ⟨_z, _y, _zb, hA⟩
    rcases hA with hA | hA
    all_goals
      have hValue := hA.1
      omega
  · rcases hThirteen with ⟨_z, _y, _zb, hA⟩
    rcases hA with hA | hA
    all_goals
      have hValue := hA.1
      omega
  · rcases hFourteen with ⟨hz, hy, _a, hzb, hyb⟩
    rcases hPQ with h | h | h | h
    · have hz16 := h.2.2.1
      omega
    · have hz16 := h.2.2.1
      omega
    · have hpb := h.2.2.2.2.2
      omega
    · rcases h with ⟨hp, hq, _z, hqb, hql, _pb⟩
      exact ⟨hp, hq, hz, hy, hqb, hql, hzLow, hzb, hyLow, hyb⟩

private theorem first_high_next_scalar
    (q z y a qLow qBack qBackAfter zLow zBackAfter yLow yBackAfter : Nat)
    (hq : q ≤ 17) (hqb : qBackAfter ≤ 1)
    (_hzb : zBackAfter ≤ 1) (_hyb : yBackAfter ≤ 1)
    (hQForward : qLow = (q + 1) / 10)
    (hQBackward : qBack = (q + qBackAfter) / 10)
    (hQZ : z + 10 * qLow = q + 8 + qBack)
    (hZForward : zLow = (z + 1) / 10)
    (hZBackward : 0 = (z + zBackAfter) / 10)
    (hZY : y + 10 * zLow = 2 * z + 1 + zBackAfter)
    (hYForward : yLow = (y + 1) / 10)
    (hYBackward : 0 = (y + yBackAfter) / 10)
    (hYA : a + 10 * yLow = 2 * y + 1 + yBackAfter) :
    z = 9 ∧ y = 9 ∧ a = 9 ∧ zLow = 1 ∧ zBackAfter = 0 ∧
      yLow = 1 ∧ yBackAfter = 0 ∧
      ((q = 1 ∧ qLow = 0 ∧ qBack = 0) ∨
        (q = 10 ∧ qLow = 1 ∧ qBack = 1)) := by
  have hz9 : z ≤ 9 := by omega
  have hy9 : y ≤ 9 := by omega
  have hql1 : qLow ≤ 1 := by omega
  have hqb1 : qBack ≤ 1 := by omega
  have hz7 : 7 ≤ z := by
    by_cases hSmall : q ≤ 8
    · have hLow : qLow = 0 := by omega
      omega
    · have hLow : qLow = 1 := by omega
      omega
  have hz : z = 9 := by omega
  have hzl : zLow = 1 := by omega
  have hzb0 : zBackAfter = 0 := by omega
  have hy : y = 9 := by omega
  have hyl : yLow = 1 := by omega
  have hyb0 : yBackAfter = 0 := by omega
  have ha : a = 9 := by omega
  refine ⟨hz, hy, ha, hzl, hzb0, hyl, hyb0, ?_⟩
  by_cases hZero : qLow = 0
  · exact Or.inl ⟨by omega, hZero, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- A current A8 large-Z endpoint with the true first P-high at its
immediate successor has only two correlated first-high rows.
Neither row occupies the true centre. -/
theorem large_endpoint_boundary_eight_rows
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hBoundary : m = j + 1) (hA8 : A j = 8) :
    EightFirstHighBoundaryRows P Q Z Y A K j := by
  have hm : FirstHighCut P K 3 (j + 1) := by
    simpa only [hBoundary] using hFirst
  have hFrame := large_endpoint_rows S P Q Z Y A B G E K m V U j
    hClass hRetained hLarge
  have hNextP : (samePrefixCut P Q Z Y K (j + 1)).pBack = 1 := by
    exact hm.reflected
  have hCurrent := first_high_current_scalar
    (samePrefixCut P Q Z Y K j) (samePrefixCut P Q Z Y K (j + 1))
    (P j) (Q j) (Z j) (Y j) (A j) hFrame.1 hA8 hNextP
  rcases hCurrent with ⟨hp, hq, hz, hy, hqb, hql, hzl, hzb, hyl, hyb⟩
  have hQBack : backCarry Q K j = 1 := by
    exact hqb
  have hQLow : carry Q (j + 1) = 1 := by
    exact hql
  have hZLow : carry Z (j + 1) = 1 := by
    exact hzl
  have hZBack : backCarry Z (K + 1) (j + 1) = 0 := by
    exact hzb
  have hYLow : carry Y (j + 1) = 1 := by
    exact hyl
  have hYBack : backCarry Y (K + 1) (j + 1) = 0 := by
    exact hyb
  have hKIndex : K - (j + 1 + 1) = K - 1 - (j + 1) := by omega
  have hKOuter : K - (j + 1) + 1 = K - j := by
    have hValid := hm.valid
    omega
  have hLongIndex : K + 1 - (j + 1 + 1) = K + 1 - 1 - (j + 1) := by omega
  have hPMap := hRows.pw_columns (j + 1) hm.valid
  have hPair : Q (j + 1) =
      2 * (P (j + 1) - 10) + backCarry P K (j + 1 + 1) := by
    simpa only [hPMap, backCarry, hKIndex] using hm.pair
  have hQ17 : Q (j + 1) ≤ 17 := by
    simpa only [hPMap] using hm.pair_bound
  have hQStep := folded_carry_transition Q K (j + 1) hm.valid
    hRows.w_admissible.2.2.2.1
  have hQForward : carry Q (j + 1 + 1) = (Q (j + 1) + 1) / 10 := by
    simpa only [hQLow] using hQStep.1
  have hQBackward : backCarry Q K (j + 1) =
      (Q (j + 1) + backCarry Q K (j + 1 + 1)) / 10 := by
    simpa only [backCarry, hKIndex] using hQStep.2
  have hQGrow := next_column_overflow_interior Q K (j + 1)
    (by omega) hm.valid hRows.w_admissible.2.2.2.1 hRows.w_growth
  have hQMap := hRows.wz_columns (j + 1) (by have hValid := hm.valid; omega)
  have hQZFull :
      Z (j + 1) + 10 * (carry Q (j + 1 + 1) + backCarry Q K j) =
        Q (j + 1) + Q j + carry Q (j + 1) + backCarry Q K (j + 1) := by
    simpa only [hQMap, backCarry, hKOuter, Nat.add_sub_cancel] using hQGrow
  have hQZ : Z (j + 1) + 10 * carry Q (j + 1 + 1) =
      Q (j + 1) + 8 + backCarry Q K (j + 1) := by
    rw [hQBack, hq, hQLow] at hQZFull
    omega
  have hZStep := folded_carry_transition Z (K + 1) (j + 1)
    (by have hValid := hm.valid; omega) hRows.z_admissible.2.2.2.1
  have hZForward : carry Z (j + 1 + 1) = (Z (j + 1) + 1) / 10 := by
    simpa only [hZLow] using hZStep.1
  have hZBackward : 0 =
      (Z (j + 1) + backCarry Z (K + 1) (j + 1 + 1)) / 10 := by
    have hZBackward' : backCarry Z (K + 1) (j + 1) =
        (Z (j + 1) + backCarry Z (K + 1) (j + 1 + 1)) / 10 := by
      simpa only [backCarry, hLongIndex] using hZStep.2
    simpa only [hZBack] using hZBackward'
  have hZMap := hRows.zy_columns (j + 1) (by have hValid := hm.valid; omega)
  have hZEquation := next_column_no_overflow Z (K + 1) (j + 1)
    (by have hValid := hm.valid; omega) hRows.z_admissible.2.2.2.1 hRows.z_nongrowth
  have hZYFull : Y (j + 1) +
      10 * (carry Z (j + 1 + 1) + backCarry Z (K + 1) (j + 1)) =
      2 * Z (j + 1) + carry Z (j + 1) + backCarry Z (K + 1) (j + 1 + 1) := by
    simpa only [hZMap, backCarry, hLongIndex] using hZEquation
  have hZY : Y (j + 1) + 10 * carry Z (j + 1 + 1) =
      2 * Z (j + 1) + 1 + backCarry Z (K + 1) (j + 1 + 1) := by
    simpa only [hZBack, hZLow, Nat.add_zero] using hZYFull
  have hYStep := folded_carry_transition Y (K + 1) (j + 1)
    (by have hValid := hm.valid; omega) hRows.y_admissible.2.2.2.1
  have hYForward : carry Y (j + 1 + 1) = (Y (j + 1) + 1) / 10 := by
    simpa only [hYLow] using hYStep.1
  have hYBackward : 0 =
      (Y (j + 1) + backCarry Y (K + 1) (j + 1 + 1)) / 10 := by
    have hYBackward' : backCarry Y (K + 1) (j + 1) =
        (Y (j + 1) + backCarry Y (K + 1) (j + 1 + 1)) / 10 := by
      simpa only [backCarry, hLongIndex] using hYStep.2
    simpa only [hYBack] using hYBackward'
  have hYMap := hRows.ya_columns (j + 1) (by have hValid := hm.valid; omega)
  have hYEquation := next_column_no_overflow Y (K + 1) (j + 1)
    (by have hValid := hm.valid; omega) hRows.y_admissible.2.2.2.1 hRows.y_nongrowth
  have hYAFull : A (j + 1) +
      10 * (carry Y (j + 1 + 1) + backCarry Y (K + 1) (j + 1)) =
      2 * Y (j + 1) + carry Y (j + 1) + backCarry Y (K + 1) (j + 1 + 1) := by
    simpa only [hYMap, backCarry, hLongIndex] using hYEquation
  have hYA : A (j + 1) + 10 * carry Y (j + 1 + 1) =
      2 * Y (j + 1) + 1 + backCarry Y (K + 1) (j + 1 + 1) := by
    simpa only [hYBack, hYLow, Nat.add_zero] using hYAFull
  have hQBit := backCarry_bounded Q K (j + 1 + 1) hRows.w_admissible.2.2.1
  have hZBit := backCarry_bounded Z (K + 1) (j + 1 + 1) hRows.z_admissible.2.2.1
  have hYBit := backCarry_bounded Y (K + 1) (j + 1 + 1) hRows.y_admissible.2.2.1
  have hNext := first_high_next_scalar
    (Q (j + 1)) (Z (j + 1)) (Y (j + 1)) (A (j + 1))
    (carry Q (j + 1 + 1)) (backCarry Q K (j + 1))
    (backCarry Q K (j + 1 + 1))
    (carry Z (j + 1 + 1)) (backCarry Z (K + 1) (j + 1 + 1))
    (carry Y (j + 1 + 1)) (backCarry Y (K + 1) (j + 1 + 1))
    hQ17 hQBit hZBit hYBit hQForward hQBackward hQZ
    hZForward hZBackward hZY hYForward hYBackward hYA
  rcases hNext with ⟨hz9, hy9, ha9, hzl1, hzb0, hyl1, hyb0, hCases⟩
  have hPBit := backCarry_bounded P K (j + 1 + 1) hRows.p_admissible.2.2.1
  have hPLarge := hm.large
  have hCorrelated :
      (P (j + 1) = 10 ∧ Q (j + 1) = 1 ∧
        backCarry P K (j + 1 + 1) = 1 ∧
        carry Q (j + 1 + 1) = 0 ∧ backCarry Q K (j + 1) = 0) ∨
      (P (j + 1) = 15 ∧ Q (j + 1) = 10 ∧
        backCarry P K (j + 1 + 1) = 0 ∧
        carry Q (j + 1 + 1) = 1 ∧ backCarry Q K (j + 1) = 1) := by
    rcases hCases with hOne | hTen
    · rcases hOne with ⟨hq1, hql0, hqb0⟩
      exact Or.inl ⟨by omega, hq1, by omega, hql0, hqb0⟩
    · rcases hTen with ⟨hq10, hql1, hqb1⟩
      exact Or.inr ⟨by omega, hq10, by omega, hql1, hqb1⟩
  have hNotCentre : j + 1 ≠ K - 1 - (j + 1) := by
    intro hCentre
    have hAtCentre := hm.centre hCentre
    have hCentreBit : backCarry P K (j + 1 + 1) = 0 := by
      simpa only [backCarry, hKIndex] using hAtCentre.2.1
    rcases hCorrelated with hTen | hFifteen
    · have hOne := hTen.2.2.1
      omega
    · have hOdd : P (j + 1) = 15 := hFifteen.1
      have hEven := hAtCentre.1
      rw [hOdd] at hEven
      omega
  have hRoom : 2 * (j + 1) + 1 < K := by
    have hHalf := hm.half
    omega
  unfold EightFirstHighBoundaryRows
  exact ⟨hz9, hy9, ha9, hp, hq, hz, hy, hA8,
    hm.low_carries (j + 1) (by omega), hm.reflected, hm.next_low,
    hQLow, hZLow, hYLow, hZBack, hYBack, hzl1, hzb0, hyl1, hyb0,
    hRoom, hCorrelated⟩

/-- The full A8 physical consequence now holds at every large-Z endpoint:
the previously separate strict-gap and equality branches both give next A9. -/
theorem large_endpoint_eight_physical_all
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hA8 : A j = 8) :
    EightNinePhysicalRows A B G E V U j := by
  by_cases hGap : j + 1 < m
  · exact large_endpoint_eight_physical S P Q Z Y A B G E K m V U j
      hRows hFirst hC hVK hClass hRetained hLarge hGap hA8
  · have hjm := hClass.2.1
    have hBoundary : m = j + 1 := by omega
    have hBoundaryRows := large_endpoint_boundary_eight_rows
      S P Q Z Y A B G E K m V U j
      hRows hFirst hClass hRetained hLarge hBoundary hA8
    have hANine := hBoundaryRows.2.2.1
    have hmK := hFirst.valid
    exact eight_nine_physical_rows A B G E V U j hC hRetained.1
      (by omega) hA8 hANine

/-- The SAME large-Z endpoint cannot emit E7, including m=j+1.
This does not conclude m<=j or eliminate other endpoint outputs. -/
theorem large_endpoint_no_seven
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) : E j ≠ 7 := by
  intro hSeven
  have hEmit := hRetained.1.emitted_balance
  have hBit := hRetained.1.exit.source_next_back_bound
  have hA8 : A j = 8 := by omega
  have hPhysical := large_endpoint_eight_physical_all
    S P Q Z Y A B G E K m V U j
    hRows hFirst hC hVK hClass hRetained hLarge hA8
  rcases hPhysical with ⟨_a, _an, _al, _bv, _bb, hE8, _g, _cases⟩
  omega

#print axioms EightFirstHighBoundaryRows
#print axioms large_endpoint_boundary_eight_rows
#print axioms large_endpoint_eight_physical_all
#print axioms large_endpoint_no_seven

end Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore
