import P196.Direct196Nongrowth.Earlier000Terminal100TenOneAncestorSixth
import P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction

/-! SOURCE_ONLY_UNCOMPILED. Entire original21 parent and the SAME six-witness contract are retained. No new age, width, carry, D-column or palindrome premise. -/

namespace P196.Direct196Nongrowth.Earlier000Terminal100TenOneThreeFour

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open P196.Direct196Nongrowth.Earlier000TenElevenFifth

open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000


open P196.Direct196Nongrowth.Earlier000Terminal100TenElevenGrowingAncestor
open P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical

open P196.Direct196Nongrowth.Earlier000Terminal100TenOneAncestorSixth
open P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction

private theorem three_ports (a b c x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) (hCG : 3 = 2 * c + z) :
    a = 9 ∧ x = 1 ∧ y = 1 := by omega

private theorem four_ports (a b c x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) (hCG : 4 = 2 * c + z) :
    a = 10 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by omega

private theorem selected_sources (u q : Nat)
    (h : (u = 9 ∧ q = 3) ∨ (u = 10 ∧ q = 4) ∨
      (u = 11 ∧ q = 5)) :
    (u = 9 → q = 3) ∧ (u = 10 → q = 4) := by omega

theorem actual196000_terminal100_ten_one_three_four
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hD2 : columnSum d Z 2 ≤ 9) :
    (
    ((    (    (    ((TerminalFourthNineContract T L W Z p g d ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
      TenElevenFifthResult (columnSum p L) L
        (columnSum g W 3) (columnSum g W 4))) ∧
    (∃ a K e J b H,
      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5)))) ∧
    (∃ a K e J b H,
      (      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        TenElevenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1))) ∧
    (∃ a K e J b H,
      ((      (      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        TenElevenFifthResult (columnSum p L) L
          (columnSum g W 3) (columnSum g W 4) ∧
        TenElevenAncestorFifth (columnSum e J) (columnSum a K)
          (columnSum p L) J K ∧
        ((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →
          8 ≤ columnSum e J 5))) ∧
      ((columnSum g W 3 = 10 ∨ columnSum g W 3 = 11) →
        (12 ≤ columnSum e J 4 ∧ columnSum e J 4 ≤ 18) ∧
        (8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L) ∧
        TenElevenGrowingPorts (columnSum b H) H ∧
        columnSum b H 4 = (columnSum e J 4 - 9) +
          9 * carry (columnSum b H) (H - 4) ∧
        columnSum e J 4 ≤ columnSum e J 5 + 10 ∧
        columnSum e J 5 ≤ columnSum e J 4 + 1)) ∧
      (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
        columnSum a K 4 = 6 ∧ columnSum e J 4 = 12 ∧
        carry (columnSum a K) (K - 4) = 0 ∧
        carry (columnSum e J) (J - 5) = 1 ∧
        carry (columnSum a K) 5 = 0 ∧
        carry (columnSum a K) (K - 5) = 0 ∧ carry (columnSum a K) 6 = 0 ∧
        ((columnSum p L 5 = 9 ∧ columnSum a K 5 = 3 ∧
          columnSum e J 5 = 11 ∧ carry (columnSum e J) (J - 6) = 0) ∨
         (columnSum p L 5 = 10 ∧ columnSum a K 5 = 4 ∧
          columnSum e J 5 = 11 ∧ carry (columnSum e J) (J - 6) = 1) ∨
         (columnSum p L 5 = 11 ∧ columnSum a K 5 = 5 ∧
          columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0))))) ∧
    (columnSum g W 3 = 10 → columnSum g W 4 = 1 →
      columnSum g W 5 ≠ 3 ∧ columnSum g W 5 ≠ 4) := by
  have hOld := actual196000_terminal100_ten_one_ancestor_sixth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2
  refine ⟨hOld, ?_⟩
  intro hG10 hGOne
  have hContract : TerminalFourthNineContract T L W Z p g d :=
    hOld.1.1.1.1.1.1.1
  have hPrevious : TerminalThirdNineContract T L W Z p g d := hContract.1
  obtain ⟨a, K, e, J, _b, _H, hSame, hOne⟩ := hOld.2
  have hCase : columnSum g W 3 = 10 ∨ columnSum g W 3 = 11 := Or.inl hG10
  have hRefined := hSame.2 hCase
  have hSelected := hSame.1.2 hCase
  obtain ⟨ha, _he, _hb, hHistory, _hProfile, _hAge, _hH6, _hJH,
    _hBGrow, _hMapB, _hIterB, _hWholeB, _hTail⟩ := hSame.1.1.1
  let q := columnSum a K
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let rawG := nextColumns r L
  have hq : Admissible K q := canonical_admissible _ _ _ ha
  have hu : Admissible L u := canonical_admissible _ _ _ hp
  have hcU0 : carry u L = 0 := hcU
  have hcV0 : carry (nextColumns u L) L = 0 := hcV
  have hcR0 : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hcVNamed : carry v L = 0 := hcV0
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU0, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcVNamed, if_true] using admissible_next v L hv
  have hK7 : 7 ≤ K :=
    Nat.le_trans (by decide : 7 ≤ 9) hRefined.2.1.2.2.1
  have hL10 : 10 ≤ L := hRefined.2.1.2.2.2
  have hL6 : 6 ≤ L := Nat.le_trans (by decide : 6 ≤ 10) hL10
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS, _hWidthSQ,
    _hWholeSQ, hQ, _hS⟩ := hHistory
  have hQGrow : carry q K = 1 := hQ.1
  have hMapQTyped : ∀ i, i < L → nextColumns q K i = u i := hMapQ
  obtain ⟨_hQ4, _hS4, _hQB4, _hSB5, _hQL5, hQB5, hQL6, hCases⟩ :=
    hOne hG10 hGOne
  have hQB5Typed : carry q (K - 5) = 0 := hQB5
  have hQL6Typed : carry q 6 = 0 := hQL6
  have hPairs : (u 5 = 9 ∧ q 5 = 3) ∨ (u 5 = 10 ∧ q 5 = 4) ∨
      (u 5 = 11 ∧ q 5 = 5) := by
    rcases hCases with h9 | h10 | h11
    · exact Or.inl ⟨h9.1, h9.2.1⟩
    · exact Or.inr (Or.inl ⟨h10.1, h10.2.1⟩)
    · exact Or.inr (Or.inr ⟨h11.1, h11.2.1⟩)
  have hSources := selected_sources (u 5) (q 5) hPairs
  have hP : TenElevenFifthResult u L 10 1 := by
    simpa only [hG10, hGOne] using hSelected.1
  obtain ⟨_hSaved, _hURange, _hVBound, _hRBound, hUDiv, hVDiv, _hRDiv,
    hAB, hBC, hCG, _hTotal, _hGBound⟩ :=
    physical_ten_one_sixth_range u L hu hL6 hcU0 hcV0 hcR0 hP
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, _hRL4, hUL5, hVL5, _hRange, _hVBound4, _hRBound4,
    _hA4, _hB4, _hC4, _hAB4, _hBC4, _hCG4, _hTen, _hEleven⟩ := hP
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    simpa only [hUL5] using hUDiv
  have hVL6 : carry v 6 = 0 := by
    change (v 5 + carry v 5) / 10 = 0
    simpa only [hVL5, Nat.add_zero] using hVDiv
  have hWidth : W = L := hPrevious.1.1.1.1
  have h5L : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 10) hL10
  have h5W : 5 < W := by simpa only [hWidth] using h5L
  have hMap5 : rawG 5 = columnSum g W 5 := by
    have h := hPrevious.1.1.1.2.1 5 h5W
    change (iterPairs u L 3).2 5 = columnSum g W 5 at h
    simpa only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] using h
  have hx := carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hy := carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hz := carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6)
  constructor
  · intro hThree
    have hEquation : 3 = 2 * r 5 + carry r (L - 6) :=
      (hMap5.trans hThree).symm.trans hCG
    have hPorts := three_ports (u 5) (v 5) (r 5)
      (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
      hx hy hz hAB hBC hEquation
    exact physical_qthree_one_one_impossible q u K L hq hu hK7 hLK
      hQGrow hMapQTyped hcU0 (hSources.1 hPorts.1) hQL6Typed hQB5Typed
      hUL6 hPorts.2.1 hPorts.2.2
  · intro hFour
    have hEquation : 4 = 2 * r 5 + carry r (L - 6) :=
      (hMap5.trans hFour).symm.trans hCG
    have hPorts := four_ports (u 5) (v 5) (r 5)
      (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
      hx hy hz hAB hBC hEquation
    exact physical_qfour_zero_triple_impossible q u K L hq hu hK7 hLK
      hQGrow hMapQTyped hcU0 hcV0 (hSources.2 hPorts.1) hQL6Typed hQB5Typed
      hUL6 hVL6 hPorts.2.1 hPorts.2.2.1 hPorts.2.2.2

#print axioms actual196000_terminal100_ten_one_three_four
end P196.Direct196Nongrowth.Earlier000Terminal100TenOneThreeFour
