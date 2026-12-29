import P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors
import P196.Direct196Nongrowth.Earlier000OneSixFourFourth
import P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The full15 canonical000 hypothesis list is unchanged.
The entire earlier combined result is retained literally.
The SAME supplied p and g gain L>=5, U3>=9, and G2=9 or17.
The fourth-column provider is the selected by_cases repair2a116bd.
No later terminal100 theorem or extra occurrence premise is used.
-/
namespace P196.Direct196Nongrowth.Earlier000TenNineActualFourthLowerBound

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000TenNineThirdColumn
open P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors
open P196.Direct196Nongrowth.Earlier000OneSixFourFourth
open P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem earlier_two (T : Nat) (hT : 8 ≤ T) : 2 ≤ T - 6 := by omega
private theorem four_from_five (L : Nat) (hL : 5 ≤ L) : 4 ≤ L := by omega
private theorem zero_lt (W : Nat) (hW : 3 ≤ W) : 0 < W := by omega
private theorem one_lt (W : Nat) (hW : 3 ≤ W) : 1 < W := by omega
private theorem two_lt (W : Nat) (hW : 3 ≤ W) : 2 < W := by omega

theorem actual196000_ten_nine_with_predecessors_nine_or_seventeen
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9) :
    ((let u := columnSum p L
    W = L ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    ((let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     v 0 = 2 ∧ r 0 = 5 ∧
     carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
     carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
     carry r (L - 1) = g 0 - 10 ∧
     nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
     carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
     0 = (u 1 + carry u (L - 2)) / 10 ∧
     1 = (v 1 + carry v (L - 2)) / 10 ∧
     g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
     SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
     SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17)))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     u 1 = 6 ∧ u 2 = 4 ∧
     ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
       r 2 = 17 + carry v (L - 3) ∧
       columnSum g W 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
      (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
       r 2 = 9 ∧ carry r (L - 3) = 1 ∧ columnSum g W 2 = 9)) ∧
     (columnSum g W 2 = 9 ∨ columnSum g W 2 = 14 ∨
      columnSum g W 2 = 15 ∨ columnSum g W 2 = 16 ∨
      columnSum g W 2 = 17))) ∧
    (∃ d K e J,
      Canonical (orbit 196 (T - 7)) d K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      3 ≤ K ∧ 3 ≤ J ∧
      let q := columnSum d K
      let s := columnSum e J
      L = K + 1 ∧ K = J ∧
      (∀ i, i < L → nextColumns q K i = columnSum p L i) ∧
      (∀ i, i < K → nextColumns s J i = q i) ∧
      (iterPairs s J 2).1 = L ∧
      (∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i) ∧
      (carry q K = 1 ∧ nextWidth q K = K + 1 ∧
       q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
       carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
       carry q (K - 1) = 1 ∧ carry q (K - 2) = 0 ∧
       carry q (K - 3) = 0) ∧
      (carry s J = 0 ∧ nextWidth s J = J ∧
       s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
       carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
       carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
       carry s (J - 3) = 1))) ∧
    (5 ≤ L ∧ 9 ≤ columnSum p L 3 ∧
      (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17)) := by
  have hOld := actual196000_ten_nine_with_predecessors
    T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1
  let u := columnSum p L
  let rawG := nextColumns (nextColumns (nextColumns u L) L) L
  have hU1 : u 1 = 6 := hOld.1.2.2.2.1
  have hU2 : u 2 = 4 := hOld.1.2.2.2.2.1
  have hFourth := actual196_one_six_four_fourth_lower_bound
    (T - 6) L p (earlier_two T hT) hp hL hu0 hU1 hU2
  have hL4 : 4 ≤ L := four_from_five L hFourth.1
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible _ _ _ hp
  have hWidth : W = L := hOld.1.1
  have hW : 3 ≤ W := by simpa only [hWidth] using hL
  change carry u L = 0 at hcU
  change carry (nextColumns u L) L = 0 at hcV
  change carry (nextColumns (nextColumns u L) L) L = 0 at hcR
  have hMap : ∀ i, i < W → rawG i = columnSum g W i := by
    intro i hi
    have h := hOld.1.2.1 i hi
    simpa only [iterPairs, nextWidth, hcU, hcV, hcR, if_true] using h
  have hRaw0 : rawG 0 = 10 := (hMap 0 (zero_lt W hW)).trans hG
  have hRaw1 : rawG 1 = 9 := (hMap 1 (one_lt W hW)).trans hG1
  have hPhysical := physical000_ten_nine_third_nine_or_seventeen
    u L hu hL4 hu0 hcU hcV hcR hRaw0 hRaw1 hU2 hFourth.2
  have hRawRange : rawG 2 = 9 ∨ rawG 2 = 17 := hPhysical.2
  have hRange : columnSum g W 2 = 9 ∨ columnSum g W 2 = 17 := by
    rcases hRawRange with hNine | hSeventeen
    · exact Or.inl ((hMap 2 (two_lt W hW)).symm.trans hNine)
    · exact Or.inr ((hMap 2 (two_lt W hW)).symm.trans hSeventeen)
  exact ⟨hOld, hFourth.1, hFourth.2, hRange⟩

#print axioms actual196000_ten_nine_with_predecessors_nine_or_seventeen

end P196.Direct196Nongrowth.Earlier000TenNineActualFourthLowerBound
