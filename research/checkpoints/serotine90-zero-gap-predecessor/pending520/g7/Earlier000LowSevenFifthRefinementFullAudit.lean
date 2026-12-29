import P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c g x y z : Nat)
    (hP : ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z))) (hG : g = 7) :
    ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)) ∧
    a = 13 ∧ b = 6 ∧ c = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  exact low_seven_fourth_profiles a b c g x y z hP hG

example
    (a b c g x y z : Nat) (h : (c ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ 3 ≤ a ∧
  0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
  b = (a + 1) % 10 + (a + x) % 10 ∧
  c = b % 10 + (b + y) % 10 ∧
  g = (c + 1) % 10 + (c + z) % 10)) :
    9 ≤ g := by
  exact seven_fifth_lower a b c g x y z h

example
    (a b c g x y z : Nat) (h : (c ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ 3 ≤ a ∧
  0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
  b = (a + 1) % 10 + (a + x) % 10 ∧
  c = b % 10 + (b + y) % 10 ∧
  g = (c + 1) % 10 + (c + z) % 10))
    (hSmall : g = 10 ∨ g = 11) :
    (c ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ 3 ≤ a ∧
  0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
  b = (a + 1) % 10 + (a + x) % 10 ∧
  c = b % 10 + (b + y) % 10 ∧
  g = (c + 1) % 10 + (c + z) % 10) ∧ (a = 3 ∧ b = 7 ∧ x = 0 ∧
  ((c = 14 ∧ g = 10 ∧ y = 0 ∧ z = 1) ∨
   (c = 15 ∧ g = 11 ∧ y = 1 ∧ z = 0))) := by
  exact seven_fifth_correlated a b c g x y z h hSmall

example
    (x y z d2 d3 : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hPair : ((fun (g x y z : Nat) =>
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
  (d2, d)) 7 x y z) = (d2, d3)) (hLow : d3 ≤ 9) :
    y = 0 ∧ d2 = 9 ∧ d3 = 8 + z := by
  exact terminal_seven_fourth_zero_port x y z d2 d3 hx hy hz hPair hLow

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hGrow : carry g N = 1) (hG3 : g 3 = 7)
    (hBackE4 : carry (nextColumns g N) (N - 3) = 0)
    (hLower : 9 ≤ g 4) : g 4 = 10 ∨ g 4 = 11 := by
  exact physical_growing_seven_small_fifth g N hg hN hGrow hG3 hBackE4 hLower

example
    (u : Nat → Nat) (L g3 : Nat) (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : (let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  ((u 3) ≤ 18 ∧ (carry u (L - 4)) ≤ 1 ∧ (carry v (L - 4)) ≤ 1 ∧ (carry r (L - 4)) ≤ 1 ∧
  1 = ((u 3) + (carry u (L - 4))) / 10 ∧
  0 = ((v 3) + (carry v (L - 4))) / 10 ∧
  1 = ((r 3) + (carry r (L - 4))) / 10 ∧
  (v 3) + 10 * ((u 3) / 10 + 1) = 2 * (u 3) + (carry u (L - 4)) ∧
  (r 3) + 10 * (((v 3) + 1) / 10) = 2 * (v 3) + 1 + (carry v (L - 4)) ∧
  (g3) + 10 * ((r 3) / 10 + 1) = 2 * (r 3) + (carry r (L - 4))) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ g3 ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ g3 = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1))) (hG7 : g3 = 7)
    (hLower : 3 ≤ u 4) :
    (let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  ((u 3) ≤ 18 ∧ (carry u (L - 4)) ≤ 1 ∧ (carry v (L - 4)) ≤ 1 ∧ (carry r (L - 4)) ≤ 1 ∧
  1 = ((u 3) + (carry u (L - 4))) / 10 ∧
  0 = ((v 3) + (carry v (L - 4))) / 10 ∧
  1 = ((r 3) + (carry r (L - 4))) / 10 ∧
  (v 3) + 10 * ((u 3) / 10 + 1) = 2 * (u 3) + (carry u (L - 4)) ∧
  (r 3) + 10 * (((v 3) + 1) / 10) = 2 * (v 3) + 1 + (carry v (L - 4)) ∧
  (g3) + 10 * ((r 3) / 10 + 1) = 2 * (r 3) + (carry r (L - 4))) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ g3 ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ g3 = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ((r 4) ≤ 18 ∧ (carry u (L - 5)) ≤ 1 ∧ (carry v (L - 5)) ≤ 1 ∧ (carry r (L - 5)) ≤ 1 ∧ 3 ≤ (u 4) ∧
  0 = ((u 4) + (carry u (L - 5))) / 10 ∧ 0 = ((v 4) + (carry v (L - 5))) / 10 ∧ 1 = ((r 4) + (carry r (L - 5))) / 10 ∧
  (v 4) = ((u 4) + 1) % 10 + ((u 4) + (carry u (L - 5))) % 10 ∧
  (r 4) = (v 4) % 10 + ((v 4) + (carry v (L - 5))) % 10 ∧
  (nextColumns r L 4) = ((r 4) + 1) % 10 + ((r 4) + (carry r (L - 5))) % 10)) ∧
    9 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4 := by
  exact physical_seven_fifth_balance u L g3 hu hL hcU hcV hcR hFourth hG7 hLower

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hKJ : K = J) (hLK : L = K + 1) (hJ : 7 ≤ J)
    (hSFlat : carry s J = 0) (hQGrow : carry q K = 1)
    (hMapS : ∀ i, i < K → nextColumns s J i = q i)
    (hMapQ : ∀ i, i < L → nextColumns q K i = u i)
    (hS3 : s 3 = 11) (hQ3 : q 3 = 3)
    (hSLow3 : carry s 3 = 0) (hQLow3 : carry q 3 = 1)
    (hU4 : u 4 = 3) :
    q 4 = 0 ∧ carry q (K - 4) = 0 ∧ carry q 4 = 0 ∧
    s 4 = 9 ∧ carry s (J - 5) = 1 ∧ carry s 4 = 1 ∧ carry s 5 = 1 := by
  exact physical_seven_upstream_fifth s q u J K L hs hq hKJ hLK hJ hSFlat hQGrow hMapS hMapQ hS3 hQ3 hSLow3 hQLow3 hU4

#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.low_seven_fourth_profiles
#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.seven_fifth_lower
#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.seven_fifth_correlated
#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.terminal_seven_fourth_zero_port
#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.physical_growing_seven_small_fifth
#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.physical_seven_fifth_balance
#print axioms P196.Direct196Nongrowth.Earlier000LowSevenFifthRefinement.physical_seven_upstream_fifth
