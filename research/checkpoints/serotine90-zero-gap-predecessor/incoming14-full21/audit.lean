import P196.Direct196Nongrowth.Earlier000Terminal100FourteenBinaryAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000AncestorFourthScalar
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth

open P196.Direct196Nongrowth.Earlier000Terminal100FourteenBinaryAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

example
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
    ((TerminalFourthNineContract T L W Z p g d ∧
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
    (∃ a K e J b H alpha beta,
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5) ∧
      alpha = carry (columnSum b H) (H - 1) ∧
      beta = carry (columnSum b H) (H - 2) ∧
      alpha ≤ 1 ∧ beta ≤ 1 ∧
      ((((∃ r R c C,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i) ∧
      (columnSum c C) 2 = 10 + 5 * alpha + 2 * beta ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i) ∧
      (columnSum c C) 2 = 10 + 5 * alpha + 2 * beta ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    alpha ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * alpha + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * alpha + 2 * beta + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2))))) := by
  exact actual196000_terminal100_fourteen_binary_ancestry
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2

example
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
    ((((    (((let u := columnSum p L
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
      (columnSum g W 2 = 9 ∨ columnSum g W 2 = 17))) ∧
    ((3 ≤ W ∧ Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    columnSum g W 2 ≠ 3 ∧ columnSum g W 2 ≠ 8 ∧
    columnSum g W 2 ≠ 12 ∧ columnSum g W 2 ≠ 17) ∧
      (columnSum g W 2 = 9))) ∧
    (let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  FourthNineProfiles (u 3) (v 3) (r 3) (columnSum g W 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ (columnSum g W 3) ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ (columnSum g W 3) = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1))) ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      let s := columnSum e J
      let q := columnSum a K
      let u := columnSum p L
      (3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)))) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (∃ a K e J b H alpha beta,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       7 ≤ J ∧
    ((s 3) ≤ 18 ∧ (s 4) ≤ 18 ∧ (carry s (J - 4)) ≤ 1 ∧ (carry q (K - 4)) ≤ 1 ∧ (carry s (J - 5)) ≤ 1 ∧
    1 = ((s 3) + (carry s (J - 4))) / 10 ∧ 0 = ((q 3) + (carry q (K - 4))) / 10 ∧ (carry s (J - 4)) = ((s 4) + (carry s (J - 5))) / 10 ∧
    (q 3) + 10 * ((s 3) / 10 + 1) = 2 * (s 3) + (carry s (J - 4)) ∧
    (u 3) + 10 * (((q 3) + 1) / 10) = (q 3) + 10 ∧
    ((u 3) = 9 ∨ (u 3) = 12 ∨ (u 3) = 13 ∨ (u 3) = 14)) ∧
    (((s 3) = 9 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 2 ∧ (u 3) = 12 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 11 ∧ (q 3) = 3 ∧ (u 3) = 13 ∧ (carry s (J - 4)) = 1) ∨
    ((s 3) = 12 ∧ (q 3) = 4 ∧ (u 3) = 14 ∧ (carry s (J - 4)) = 0) ∨
    ((s 3) = 14 ∧ (q 3) = 9 ∧ (u 3) = 9 ∧ (carry s (J - 4)) = 1 ∧ (carry q (K - 4)) = 0)) ∧
    ((s 3) = 9 ∨ (s 3) = 11 ∨ (s 3) = 12 ∨ (s 3) = 14) ∧
    (((s 3) = 9 ∨ (s 3) = 14) → 9 ≤ (s 4)) ∧ ((s 3) = 12 → (s 4) ≤ 9)) ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      (let q := columnSum b H
       let L := H
       carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1) ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5) ∧
      alpha = carry (columnSum b H) (H - 1) ∧
      beta = carry (columnSum b H) (H - 2) ∧
      alpha ≤ 1 ∧ beta ≤ 1 ∧
      ((((∃ r R c C,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i) ∧
      (columnSum c C) 2 = 10 + 5 * alpha + 2 * beta ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (T - 10)) r R ∧
      Canonical (orbit 196 (T - 11)) c C ∧
      Canonical (orbit 196 (T - 12)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum b H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * alpha ∧ (columnSum r R) 2 = 1 + 10 * alpha + 4 * beta ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = alpha ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = alpha ∧ carry (columnSum r R) (R - 3) = beta) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * alpha ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum b H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum b H i) ∧
      (columnSum c C) 2 = 10 + 5 * alpha + 2 * beta ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    alpha ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * alpha + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * alpha + 2 * beta + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2))))) := by
  exact actual196000_terminal100_fourteen_binary_ancestry
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2

#print axioms P196.Direct196Nongrowth.Earlier000Terminal100FourteenBinaryAncestry.actual196000_terminal100_fourteen_binary_ancestry
