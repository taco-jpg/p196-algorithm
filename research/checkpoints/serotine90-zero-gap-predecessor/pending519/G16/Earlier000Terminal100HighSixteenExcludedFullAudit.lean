import P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 600000

open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenSixth

open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenExcluded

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
    (hD2 : columnSum d Z 2 ≤ 9) 
    (hD3 : columnSum d Z 3 ≤ 9) :
    (((((((((((((((    (((let u := columnSum p L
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
    (let q := columnSum g W
    let e := nextColumns q W
    let b := nextColumns e (W + 1)
    carry q (W - 3) = (q 3 + carry q (W - 4)) / 10 ∧
    (fun (g x y z : Nat) =>
    let h := (g + x) / 10
    let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
    let p := (e + y) / 10
    let e2 := 9 - 9 * h
    let p2 := (e2 + p) / 10
    let b2 := 2 * e2 + p - 10 * p2
    let b := 2 * e + y - 10 * (e / 10 + p)
    let q := (b + z) / 10
    let q2 := (b2 + q) / 10
    let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
    let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
    (d2, d)) (q 3) (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3)) ∧
    (let q := columnSum g W
     let r := columnSum d Z
     (q 3 = 4 ∨ q 3 = 5 ∨ q 3 = 6 ∨ q 3 = 7 ∨
      q 3 = 9 ∨ q 3 = 10 ∨ q 3 = 11 ∨ q 3 = 13 ∨
      q 3 = 14 ∨ q 3 = 15 ∨ q 3 = 16) ∧
    (r 2 = 0 ∨ r 2 = 1 ∨ r 2 = 9) ∧
    (r 2 = 9 ↔ carry q (W - 3) = 0) ∧
    (r 2 ≤ 1 ↔ carry q (W - 3) = 1))) ∧
    ((    (((let u := columnSum p L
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
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)) ∧
    (let q := columnSum g W
    let e := nextColumns q W
    let b := nextColumns e (W + 1)
    carry q (W - 3) = (q 3 + carry q (W - 4)) / 10 ∧
    (fun (g x y z : Nat) =>
    let h := (g + x) / 10
    let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
    let p := (e + y) / 10
    let e2 := 9 - 9 * h
    let p2 := (e2 + p) / 10
    let b2 := 2 * e2 + p - 10 * p2
    let b := 2 * e + y - 10 * (e / 10 + p)
    let q := (b + z) / 10
    let q2 := (b2 + q) / 10
    let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
    let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
    (d2, d)) (q 3) (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3)) ∧
    (let q := columnSum g W
     let r := columnSum d Z
     r 0 = 4 ∧
    r 1 = 3 + carry q (W - 3) ∧ (r 1 = 3 ∨ r 1 = 4) ∧
    (r 2 = 9 ↔ carry q (W - 3) = 0) ∧
    (r 2 ≤ 3 ↔ carry q (W - 3) = 1))) ∧
    (((carry (columnSum g W) (W - 3)) = 0 ∧ (columnSum d Z 1) = 3 ∧ (columnSum d Z 2) = 9 ∧
      ((columnSum g W 3) = 4 ∨ (columnSum g W 3) = 5 ∨ (columnSum g W 3) = 6 ∨ (columnSum g W 3) = 7 ∨ (columnSum g W 3) = 9) ∧ ((columnSum g W 3) = 9 → (carry (columnSum g W) (W - 4)) = 0)) ∨
    ((carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧ (columnSum d Z 2) ≤ 1 ∧
      ((columnSum g W 3) = 9 ∨ (columnSum g W 3) = 10 ∨ (columnSum g W 3) = 11 ∨ (columnSum g W 3) = 13 ∨ (columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16) ∧ ((columnSum g W 3) = 9 → (carry (columnSum g W) (W - 4)) = 1)))) ∧
    (((carry (columnSum g W) (W - 3)) = 0 ∧ (columnSum d Z 1) = 3 ∧ (columnSum d Z 2) = 9 ∧
      ((columnSum g W 3) = 4 ∨ (columnSum g W 3) = 5 ∨ (columnSum g W 3) = 6 ∨ (columnSum g W 3) = 7 ∨ (columnSum g W 3) = 9)) ∨
    ((carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧ (columnSum d Z 2) = 0 ∧ ((columnSum g W 3) = 9 ∨ (columnSum g W 3) = 10 ∨ (columnSum g W 3) = 11)) ∨
    ((carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧ (columnSum d Z 2) = 1 ∧
      ((columnSum g W 3) = 13 ∨ (columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16)))) ∧
    ((((columnSum g W 3) = 4 ∨ (columnSum g W 3) = 5) → (columnSum p L 3) = 12) ∧
    (((columnSum g W 3) = 6 ∨ (columnSum g W 3) = 7 ∨ (columnSum g W 3) = 10 ∨ (columnSum g W 3) = 11 ∨ (columnSum g W 3) = 13) → (columnSum p L 3) = 13) ∧
    (((columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16) → (columnSum p L 3) = 14) ∧
    ((columnSum d Z 2) = 1 → (carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧
      (((columnSum p L 3) = 13 ∧ (columnSum g W 3) = 13) ∨
       ((columnSum p L 3) = 14 ∧ ((columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16)))))) ∧
    (((((    (((let u := columnSum p L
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
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum d Z 2 = 1 →
       (((u 3) = 13 ∧ (v 3) = 7 ∧ (r 3) = 16 ∧ (columnSum g W 3) = 13 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 8 ∧ (r 3) = 17 ∧ (columnSum g W 3) = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 0) ∨
    ((u 3) = 14 ∧ (v 3) = 8 ∧ (r 3) = 17 ∧ (columnSum g W 3) = 15 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 8 ∧ (r 3) = 18 ∧ (columnSum g W 3) = 16 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 0)) ∧
       ((columnSum g W 3 = 13 ∧ 9 ≤ u 4 ∧ 9 ≤ v 4 ∧ 9 ≤ r 4) ∨
    (columnSum g W 3 = 14 ∧ u 4 ≤ 9 ∧ v 4 ≤ 9 ∧ r 4 ≤ 9) ∨
    (columnSum g W 3 = 15 ∧ u 4 ≤ 9 ∧ v 4 ≤ 9 ∧ 9 ≤ r 4) ∨
    (columnSum g W 3 = 16 ∧ u 4 ≤ 9 ∧ 9 ≤ v 4 ∧ r 4 ≤ 9)))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum g W 3 = 15 →
       (fun (a b c d x y z : Nat) => x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
    0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
    b + 10 * ((a + 1) / 10) = 2 * a + 1 + x ∧
    c + 10 * (b / 10) = 2 * b + y ∧
    d + 10 * ((c + 1) / 10 + 1) = 2 * c + 1 + z)
         (u 4) (v 4) (r 4) (columnSum g W 4)
         (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) ∧
       u 4 = 9 ∧ v 4 = 9 ∧ r 4 = 18 ∧
       carry u (L - 5) = 0 ∧ carry v (L - 5) = 0 ∧
       columnSum g W 4 = 17 + carry r (L - 5) ∧
       (columnSum g W 4 = 17 ∨ columnSum g W 4 = 18))) ∧
    (((((((((    (((let u := columnSum p L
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
    (let q := columnSum g W
    let e := nextColumns q W
    let b := nextColumns e (W + 1)
    carry q (W - 3) = (q 3 + carry q (W - 4)) / 10 ∧
    (fun (g x y z : Nat) =>
    let h := (g + x) / 10
    let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
    let p := (e + y) / 10
    let e2 := 9 - 9 * h
    let p2 := (e2 + p) / 10
    let b2 := 2 * e2 + p - 10 * p2
    let b := 2 * e + y - 10 * (e / 10 + p)
    let q := (b + z) / 10
    let q2 := (b2 + q) / 10
    let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
    let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
    (d2, d)) (q 3) (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3)) ∧
    (let q := columnSum g W
     let r := columnSum d Z
     (q 3 = 4 ∨ q 3 = 5 ∨ q 3 = 6 ∨ q 3 = 7 ∨
      q 3 = 9 ∨ q 3 = 10 ∨ q 3 = 11 ∨ q 3 = 13 ∨
      q 3 = 14 ∨ q 3 = 15 ∨ q 3 = 16) ∧
    (r 2 = 0 ∨ r 2 = 1 ∨ r 2 = 9) ∧
    (r 2 = 9 ↔ carry q (W - 3) = 0) ∧
    (r 2 ≤ 1 ↔ carry q (W - 3) = 1))) ∧
    ((    (((let u := columnSum p L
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
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)) ∧
    (let q := columnSum g W
    let e := nextColumns q W
    let b := nextColumns e (W + 1)
    carry q (W - 3) = (q 3 + carry q (W - 4)) / 10 ∧
    (fun (g x y z : Nat) =>
    let h := (g + x) / 10
    let e := g + 10 - 9 * h - 10 * ((g + 1) / 10)
    let p := (e + y) / 10
    let e2 := 9 - 9 * h
    let p2 := (e2 + p) / 10
    let b2 := 2 * e2 + p - 10 * p2
    let b := 2 * e + y - 10 * (e / 10 + p)
    let q := (b + z) / 10
    let q2 := (b2 + q) / 10
    let d2 := 2 * b2 + q - 10 * (b2 / 10 + q2)
    let d := 2 * b + b2 / 10 + z - 10 * ((b + b2 / 10) / 10 + q)
    (d2, d)) (q 3) (carry q (W - 4))
      (carry e (W - 3)) (carry b (W - 3)) =
      (columnSum d Z 2, columnSum d Z 3)) ∧
    (let q := columnSum g W
     let r := columnSum d Z
     r 0 = 4 ∧
    r 1 = 3 + carry q (W - 3) ∧ (r 1 = 3 ∨ r 1 = 4) ∧
    (r 2 = 9 ↔ carry q (W - 3) = 0) ∧
    (r 2 ≤ 3 ↔ carry q (W - 3) = 1))) ∧
    (((carry (columnSum g W) (W - 3)) = 0 ∧ (columnSum d Z 1) = 3 ∧ (columnSum d Z 2) = 9 ∧
      ((columnSum g W 3) = 4 ∨ (columnSum g W 3) = 5 ∨ (columnSum g W 3) = 6 ∨ (columnSum g W 3) = 7 ∨ (columnSum g W 3) = 9) ∧ ((columnSum g W 3) = 9 → (carry (columnSum g W) (W - 4)) = 0)) ∨
    ((carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧ (columnSum d Z 2) ≤ 1 ∧
      ((columnSum g W 3) = 9 ∨ (columnSum g W 3) = 10 ∨ (columnSum g W 3) = 11 ∨ (columnSum g W 3) = 13 ∨ (columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16) ∧ ((columnSum g W 3) = 9 → (carry (columnSum g W) (W - 4)) = 1)))) ∧
    (((carry (columnSum g W) (W - 3)) = 0 ∧ (columnSum d Z 1) = 3 ∧ (columnSum d Z 2) = 9 ∧
      ((columnSum g W 3) = 4 ∨ (columnSum g W 3) = 5 ∨ (columnSum g W 3) = 6 ∨ (columnSum g W 3) = 7 ∨ (columnSum g W 3) = 9)) ∨
    ((carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧ (columnSum d Z 2) = 0 ∧ ((columnSum g W 3) = 9 ∨ (columnSum g W 3) = 10 ∨ (columnSum g W 3) = 11)) ∨
    ((carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧ (columnSum d Z 2) = 1 ∧
      ((columnSum g W 3) = 13 ∨ (columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16)))) ∧
    ((((columnSum g W 3) = 4 ∨ (columnSum g W 3) = 5) → (columnSum p L 3) = 12) ∧
    (((columnSum g W 3) = 6 ∨ (columnSum g W 3) = 7 ∨ (columnSum g W 3) = 10 ∨ (columnSum g W 3) = 11 ∨ (columnSum g W 3) = 13) → (columnSum p L 3) = 13) ∧
    (((columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16) → (columnSum p L 3) = 14) ∧
    ((columnSum d Z 2) = 1 → (carry (columnSum g W) (W - 3)) = 1 ∧ (columnSum d Z 1) = 4 ∧
      (((columnSum p L 3) = 13 ∧ (columnSum g W 3) = 13) ∨
       ((columnSum p L 3) = 14 ∧ ((columnSum g W 3) = 14 ∨ (columnSum g W 3) = 15 ∨ (columnSum g W 3) = 16)))))) ∧
    (((((    (((let u := columnSum p L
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
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum d Z 2 = 1 →
       (((u 3) = 13 ∧ (v 3) = 7 ∧ (r 3) = 16 ∧ (columnSum g W 3) = 13 ∧ (carry u (L - 4)) = 1 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 8 ∧ (r 3) = 17 ∧ (columnSum g W 3) = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 0) ∨
    ((u 3) = 14 ∧ (v 3) = 8 ∧ (r 3) = 17 ∧ (columnSum g W 3) = 15 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 0 ∧ (carry r (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (v 3) = 8 ∧ (r 3) = 18 ∧ (columnSum g W 3) = 16 ∧ (carry u (L - 4)) = 0 ∧ (carry v (L - 4)) = 1 ∧ (carry r (L - 4)) = 0)) ∧
       ((columnSum g W 3 = 13 ∧ 9 ≤ u 4 ∧ 9 ≤ v 4 ∧ 9 ≤ r 4) ∨
    (columnSum g W 3 = 14 ∧ u 4 ≤ 9 ∧ v 4 ≤ 9 ∧ r 4 ≤ 9) ∨
    (columnSum g W 3 = 15 ∧ u 4 ≤ 9 ∧ v 4 ≤ 9 ∧ 9 ≤ r 4) ∨
    (columnSum g W 3 = 16 ∧ u 4 ≤ 9 ∧ 9 ≤ v 4 ∧ r 4 ≤ 9)))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum g W 3 = 16 →
       5 ≤ u 4 ∧
       (((u 4) = 5 ∨ (u 4) = 6 ∨ (u 4) = 9) ∧
    2 ≤ (r 4) ∧ 5 ≤ (columnSum g W 4) ∧ (columnSum g W 4) ≤ 18 ∧
    ((u 4) = 5 → (v 4) = 11 + (carry u (L - 5)) ∧ (r 4) = 2 + 2 * (carry u (L - 5)) + (carry v (L - 5)) ∧
      (columnSum g W 4) = 5 + 4 * (carry u (L - 5)) + 2 * (carry v (L - 5)) + (carry r (L - 5))) ∧
    ((u 4) = 6 → (v 4) = 13 + (carry u (L - 5)) ∧ (r 4) = 6 + 2 * (carry u (L - 5)) + (carry v (L - 5))) ∧
    ((u 4) = 9 → (v 4) = 9 ∧ (r 4) = 9 ∧ (columnSum g W 4) = 9 ∧ (carry u (L - 5)) = 0 ∧ (carry v (L - 5)) = 1 ∧ (carry r (L - 5)) = 0)))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      ((fun (s q u b : Nat → Nat) (J K g3 : Nat) =>
    (g3 = 15 ∨ g3 = 16) →
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3)))) ∧
    (∃ a K e J b H, ((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      ((fun (s q u b : Nat → Nat) (J K g3 : Nat) =>
    (g3 = 15 ∨ g3 = 16) →
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3))) ∧ (columnSum d Z 2 = 1 → (columnSum g W 3 = 15 ∨ columnSum g W 3 = 16) ∧
        columnSum b H 1 = 11 ∧ columnSum b H 4 ≠ 10 ∧
        (((columnSum p L 4) = 5 ∧ (columnSum a K 4) = 10 ∧ (columnSum e J 4) = 4 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 6 ∧ (columnSum a K 4) = 11 ∧ (columnSum e J 4) = 5 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 5 ∧ (columnSum e J 4) = 2 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 0) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 14 ∧ (columnSum e J 4) = 6 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1)) ∧
        (columnSum b H 4 = 12 ∨ columnSum b H 4 = 14 ∨
         columnSum b H 4 = 15 ∨ columnSum b H 4 = 16)))) ∧
    (∃ a K e J b H,
      (((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      ((fun (s q u b : Nat → Nat) (J K g3 : Nat) =>
    (g3 = 15 ∨ g3 = 16) →
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3))) ∧ (columnSum d Z 2 = 1 → (columnSum g W 3 = 15 ∨ columnSum g W 3 = 16) ∧
        columnSum b H 1 = 11 ∧ columnSum b H 4 ≠ 10 ∧
        (((columnSum p L 4) = 5 ∧ (columnSum a K 4) = 10 ∧ (columnSum e J 4) = 4 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 6 ∧ (columnSum a K 4) = 11 ∧ (columnSum e J 4) = 5 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 5 ∧ (columnSum e J 4) = 2 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 0) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 14 ∧ (columnSum e J 4) = 6 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1)) ∧
        (columnSum b H 4 = 12 ∨ columnSum b H 4 = 14 ∨
         columnSum b H 4 = 15 ∨ columnSum b H 4 = 16))) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧
    ((u 4 = 5 ∧ q 4 = 10 ∧ s 4 = 4 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2))) ∧
    (∃ a K e J b H,
      ((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      ((fun (s q u b : Nat → Nat) (J K g3 : Nat) =>
    (g3 = 15 ∨ g3 = 16) →
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3))) ∧ (columnSum d Z 2 = 1 → (columnSum g W 3 = 15 ∨ columnSum g W 3 = 16) ∧
        columnSum b H 1 = 11 ∧ columnSum b H 4 ≠ 10 ∧
        (((columnSum p L 4) = 5 ∧ (columnSum a K 4) = 10 ∧ (columnSum e J 4) = 4 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 6 ∧ (columnSum a K 4) = 11 ∧ (columnSum e J 4) = 5 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 5 ∧ (columnSum e J 4) = 2 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 0) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 14 ∧ (columnSum e J 4) = 6 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1)) ∧
        (columnSum b H 4 = 12 ∨ columnSum b H 4 = 14 ∨
         columnSum b H 4 = 15 ∨ columnSum b H 4 = 16))) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧
    ((u 4 = 5 ∧ q 4 = 10 ∧ s 4 = 4 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2)) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧ b 4 ≠ 14 ∧
    ((u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧ b 4 = 15 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∧
    (b 4 = 15 → g3 = 16))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2))) ∧
    ∃ a K e J b H,
      (((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      ((fun (s q u b : Nat → Nat) (J K g3 : Nat) =>
    (g3 = 15 ∨ g3 = 16) →
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3))) ∧ (columnSum d Z 2 = 1 → (columnSum g W 3 = 15 ∨ columnSum g W 3 = 16) ∧
        columnSum b H 1 = 11 ∧ columnSum b H 4 ≠ 10 ∧
        (((columnSum p L 4) = 5 ∧ (columnSum a K 4) = 10 ∧ (columnSum e J 4) = 4 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 6 ∧ (columnSum a K 4) = 11 ∧ (columnSum e J 4) = 5 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 5 ∧ (columnSum e J 4) = 2 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 0) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 14 ∧ (columnSum e J 4) = 6 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1)) ∧
        (columnSum b H 4 = 12 ∨ columnSum b H 4 = 14 ∨
         columnSum b H 4 = 15 ∨ columnSum b H 4 = 16))) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧
    ((u 4 = 5 ∧ q 4 = 10 ∧ s 4 = 4 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2)) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧ b 4 ≠ 14 ∧
    ((u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧ b 4 = 15 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∧
    (b 4 = 15 → g3 = 16))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2)) ∧
      (columnSum g W 3 = 16 → columnSum b H 4 = 16 →
      W = L ∧ (∀ i, i < W →
      nextColumns (nextColumns (nextColumns (columnSum p L) L) L) L i =
        columnSum g W i) ∧
      columnSum b H 5 = 17 ∧
      (((columnSum e J) 5 = 15 ∧ (columnSum a K) 5 = 10 + carry (columnSum e J) (J-6) ∧
    (columnSum p L) 5 = 6 + carry (columnSum e J) (J-6) ∧ carry (columnSum e J) (J-6) ≤ 1) ∧
    (let v := nextColumns (columnSum p L) L
    let r := nextColumns v L
    let g := nextColumns r L
    ((carry (columnSum p L) (L-6)) ≤ 1 ∧ (carry v (L-6)) ≤ 1 ∧ (carry r (L-6)) ≤ 1 ∧ (((columnSum p L) 5) = 6 ∨ ((columnSum p L) 5) = 7) ∧
  0 = ((r 5)+(carry r (L-6)))/10 ∧
  (v 5) = (((columnSum p L) 5)+1)%10 + (((columnSum p L) 5)+(carry (columnSum p L) (L-6)))%10 ∧
  (r 5) = (v 5)%10 + ((v 5)+(carry v (L-6)))%10 ∧
  (g 5) = ((r 5)+1)%10 + ((r 5)+(carry r (L-6)))%10) ∧
    (((columnSum p L) 5) = 6 ∧
  (((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 13 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 14 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 15 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 16 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 17 ∧ (carry (columnSum p L) (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 18 ∧ (carry (columnSum p L) (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 9 ∧ (g 5) = 9 ∧ (carry (columnSum p L) (L-6)) = 1 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0))) ∧
    carry (columnSum p L) 6 = 0 ∧ carry v 6 = 1 ∧
    carry (columnSum p L) (L-5) = 0 ∧ carry v (L-5) = 1) ∧
    carry (columnSum e J) (J-6) = 0 ∧ (columnSum a K) 5 = 10))) ∧
    ∃ a K e J b H,
      ((((((((Canonical (orbit 196 (T - 7)) a K ∧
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
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      (let s := columnSum e J
       let q := columnSum a K
       let u := columnSum p L
       (s 3 = 9 ∧ q 3 = 9 ∧ u 3 = 9 ∧
      carry s (J - 4) = 1 ∧ carry q (K - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 2 ∧ u 3 = 12 ∧ carry s (J - 4) = 0) ∨
    (s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ carry s (J - 4) = 1) ∨
    (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧ carry s (J - 4) = 0)) ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      (fun (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat) =>
      d2 = 1 → h = 1 ∧ d1 = 4 ∧
      ((s 3 = 11 ∧ q 3 = 3 ∧ u 3 = 13 ∧ g3 = 13 ∧
        carry s (J - 4) = 1) ∨
       (s 3 = 12 ∧ q 3 = 4 ∧ u 3 = 14 ∧
        (g3 = 14 ∨ g3 = 15 ∨ g3 = 16) ∧
        carry s (J - 4) = 0 ∧
        b 2 = 2 ∧ b 3 = 9 ∧ carry b 3 = 0 ∧ carry b 4 = 0 ∧
        carry b (H - 2) = 0 ∧ carry b (H - 3) = 1 ∧ carry b (H - 4) = 1))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      ((fun (s q u b : Nat → Nat) (J K g3 : Nat) =>
    (g3 = 15 ∨ g3 = 16) →
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))) (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3))) ∧ (columnSum d Z 2 = 1 → (columnSum g W 3 = 15 ∨ columnSum g W 3 = 16) ∧
        columnSum b H 1 = 11 ∧ columnSum b H 4 ≠ 10 ∧
        (((columnSum p L 4) = 5 ∧ (columnSum a K 4) = 10 ∧ (columnSum e J 4) = 4 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 6 ∧ (columnSum a K 4) = 11 ∧ (columnSum e J 4) = 5 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 1) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 5 ∧ (columnSum e J 4) = 2 ∧
            (carry (columnSum e J) (J - 5)) = 0 ∧ (carry (columnSum a K) (K - 4)) = 0) ∨
         ((columnSum p L 4) = 9 ∧ (columnSum a K 4) = 14 ∧ (columnSum e J 4) = 6 ∧
            (carry (columnSum e J) (J - 5)) = 1 ∧ (carry (columnSum a K) (K - 4)) = 1)) ∧
        (columnSum b H 4 = 12 ∨ columnSum b H 4 = 14 ∨
         columnSum b H 4 = 15 ∨ columnSum b H 4 = 16))) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧
    ((u 4 = 5 ∧ q 4 = 10 ∧ s 4 = 4 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2)) ∧
      (fun (s q u b : Nat → Nat) (J K g3 d2 : Nat) =>
    d2 = 1 → (g3 = 15 ∨ g3 = 16) ∧
    b 1 = 11 ∧ b 4 ≠ 10 ∧ b 4 ≠ 12 ∧ b 4 ≠ 14 ∧
    ((u 4 = 6 ∧ q 4 = 11 ∧ s 4 = 5 ∧ b 4 = 15 ∧
       carry s (J - 5) = 0 ∧ carry q (K - 4) = 1) ∨
     (u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
       carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)) ∧
    (b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 → u 4 = 9 ∧ q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
      carry s (J - 5) = 1 ∧ carry q (K - 4) = 1) ∧
    (b 4 = 15 → g3 = 16))
      (columnSum e J) (columnSum a K) (columnSum p L) (columnSum b H)
      J K (columnSum g W 3) (columnSum d Z 2)) ∧
      (columnSum g W 3 = 16 → columnSum b H 4 = 16 →
      W = L ∧ (∀ i, i < W →
      nextColumns (nextColumns (nextColumns (columnSum p L) L) L) L i =
        columnSum g W i) ∧
      columnSum b H 5 = 17 ∧
      (((columnSum e J) 5 = 15 ∧ (columnSum a K) 5 = 10 + carry (columnSum e J) (J-6) ∧
    (columnSum p L) 5 = 6 + carry (columnSum e J) (J-6) ∧ carry (columnSum e J) (J-6) ≤ 1) ∧
    (let v := nextColumns (columnSum p L) L
    let r := nextColumns v L
    let g := nextColumns r L
    ((carry (columnSum p L) (L-6)) ≤ 1 ∧ (carry v (L-6)) ≤ 1 ∧ (carry r (L-6)) ≤ 1 ∧ (((columnSum p L) 5) = 6 ∨ ((columnSum p L) 5) = 7) ∧
  0 = ((r 5)+(carry r (L-6)))/10 ∧
  (v 5) = (((columnSum p L) 5)+1)%10 + (((columnSum p L) 5)+(carry (columnSum p L) (L-6)))%10 ∧
  (r 5) = (v 5)%10 + ((v 5)+(carry v (L-6)))%10 ∧
  (g 5) = ((r 5)+1)%10 + ((r 5)+(carry r (L-6)))%10) ∧
    (((columnSum p L) 5) = 6 ∧
  (((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 13 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 14 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 15 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 16 ∧ (carry (columnSum p L) (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 17 ∧ (carry (columnSum p L) (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 18 ∧ (carry (columnSum p L) (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 9 ∧ (g 5) = 9 ∧ (carry (columnSum p L) (L-6)) = 1 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0))) ∧
    carry (columnSum p L) 6 = 0 ∧ carry v 6 = 1 ∧
    carry (columnSum p L) (L-5) = 0 ∧ carry v (L-5) = 1) ∧
    carry (columnSum e J) (J-6) = 0 ∧ (columnSum a K) 5 = 10))) ∧ (columnSum g W 3 = 16 → columnSum b H 4 ≠ 16)) ∧ columnSum g W 3 ≠ 16 := by
  have hFinal := actual196000_terminal100_high_sixteen_excluded
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  refine ⟨?_, hFinal.2⟩
  have hB16 := hFinal.1
  refine ⟨?_, hB16.2⟩
  have hJoin := hB16.1
  refine ⟨?_, hJoin.2⟩
  have hOuter := hJoin.1
  refine ⟨?_, hOuter.2⟩
  have hNew := hOuter.1
  refine ⟨?_, hNew.2⟩
  have hRaw := hNew.1
  refine ⟨?_, hRaw.2⟩
  have h := hRaw.1
  have f := h.1
  have s := h.2.1
  refine ⟨?_, ?_, h.2.2⟩
  · let c := f.1.1.1.1.1
    refine ⟨⟨⟨⟨⟨?_, f.1.1.1.1.2⟩, f.1.1.1.2⟩,
      f.1.1.2⟩, f.1.2⟩, f.2⟩
    exact ⟨c.1, ⟨c.2.1.1.1, c.2.1.1.2, c.2.1.2.1, c.2.1.2.2⟩, c.2.2⟩
  · let c := s.1.1.1.1.1
    refine ⟨⟨⟨⟨⟨?_, s.1.1.1.1.2⟩, s.1.1.1.2⟩,
      s.1.1.2⟩, s.1.2⟩, s.2⟩
    exact ⟨c.1, ⟨c.2.1.1.1, c.2.1.1.2, c.2.1.2.1, c.2.1.2.2⟩, c.2.2⟩

#print axioms actual196000_terminal100_high_sixteen_excluded
