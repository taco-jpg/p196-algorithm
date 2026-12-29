import P196.Direct196Nongrowth.Earlier000TenNineActual196
import P196.Direct196Nongrowth.Earlier000OneSixFourActual196

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The complete canonical000 result is the first conjunct, unchanged.
The second conjunct ties its forced [1,6,4] oldest row to the SAME actual
predecessors at T-7 and T-8, including every active map and carry port.
Only the age bound changes from T>=7 to T>=8 to supply two predecessors.
No new occurrence, inverse, center, tail-shape or growth premise is added.
-/
namespace P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000TenNineThirdColumn
open P196.Direct196Nongrowth.Earlier000TenNineActual196
open P196.Direct196Nongrowth.Earlier000OneSixFourActual196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem seven_from_eight (T : Nat) (hT : 8 ≤ T) :
    7 ≤ T := by omega
private theorem earlier_two (T : Nat) (hT : 8 ≤ T) :
    2 ≤ T - 6 := by omega
private theorem previous_one (T : Nat) :
    T - 6 - 1 = T - 7 := by omega
private theorem previous_two (T : Nat) :
    T - 6 - 2 = T - 8 := by omega

theorem actual196000_ten_nine_with_predecessors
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
    (let u := columnSum p L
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
       carry s (J - 3) = 1)) := by
  have hOld := actual196000_ten_nine_third_profiles
    T L W p g (seven_from_eight T hT) hp hg hL hu0 hcU hcV hcR hG hG1
  have hIncoming := actual196_one_six_four_two_predecessors
    (T - 6) L p (earlier_two T hT) hp hL hu0
    hOld.2.2.2.1 hOld.2.2.2.2.1
  rw [previous_one T, previous_two T] at hIncoming
  exact ⟨hOld, hIncoming⟩

#print axioms actual196000_ten_nine_with_predecessors

end P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors
