import P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenEightEightAncestorPhysical
open P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar
open P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

/-- Complete named full18 imported physical contract. -/
example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPrior : TenEightEightAncestorContract b s q u H J K L)
    (hSmall : u 6 ≤ 1) :
    TenEightEightAncestorContract b s q u H J K L ∧
    (s 5 = 4 → b 5 = 9 * carry b (H - 5) ∧
      carry b 6 = carry b (H - 5) ∧ s 6 ≤ 10) ∧
    TenEightEightSixthRows (s 5) (s 6) (q 6) (u 6)
      (carry q (K - 6)) (carry s (J - 7)) (carry q (K - 7)) ∧
    (u 6 = 0 → carry u (L - 7) = 1) := by
  exact physical_ten_eight_eight_sixth_ancestors b s q u H J K L hb hs hq hu hH hJH hGrowB hBS hPrior hSmall

/-- Complete expanded full18 imported physical contract, all retained ports, and SAME zero arm. -/
example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPrior : (fun (b s q u : Nat → Nat) (H J K L : Nat) =>
(((fun (s q u : Nat → Nat) (J K L : Nat) =>
3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (fun (q : Nat → Nat) (K : Nat) =>
carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) q K ∧ (fun (s : Nat → Nat) (J : Nat) =>
carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1) s J) s q u J K L ∧ (fun (s q u : Nat → Nat) (J K : Nat) =>
s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  (fun (a q s x y z low : Nat) =>
(a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) s q u J K) ∧
      q 5 = 1 + 9 * carry q (K - 5) ∧
      carry q 6 = carry q (K - 5) ∧ u 6 ≤ 11) ∧
    (fun (b : Nat → Nat) (H : Nat) =>
nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    (fun (a p x y : Nat) =>
(p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) b H ∧ (fun (s q : Nat → Nat) (J K : Nat) =>
q 5 = 10 ∧ carry q 6 = 1 ∧ carry q (K - 5) = 1 ∧
  carry s (J - 6) = 1 ∧
  ((q 4 = 7 ∧ s 4 = 13 ∧ s 5 = 4 ∧ carry s 6 = 0) ∨
   (q 4 = 16 ∧ s 4 = 17 ∧ s 5 = 14 ∧ carry s 6 = 1))) s q J K) b s q u H J K L)
    (hSmall : u 6 ≤ 1) :
    (fun (b s q u : Nat → Nat) (H J K L : Nat) =>
(((fun (s q u : Nat → Nat) (J K L : Nat) =>
3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (fun (q : Nat → Nat) (K : Nat) =>
carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) q K ∧ (fun (s : Nat → Nat) (J : Nat) =>
carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1) s J) s q u J K L ∧ (fun (s q u : Nat → Nat) (J K : Nat) =>
s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  (fun (a q s x y z low : Nat) =>
(a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)) (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) s q u J K) ∧
      q 5 = 1 + 9 * carry q (K - 5) ∧
      carry q 6 = carry q (K - 5) ∧ u 6 ≤ 11) ∧
    (fun (b : Nat → Nat) (H : Nat) =>
nextColumns b H 3 = 11 ∧
  (12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) ∧
  b 3 = 9 + 9 * carry b (H - 3) ∧
  carry b 4 = carry b (H - 3) ∧
  carry b 3 ≤ carry b (H - 3) ∧
  (carry b (H - 3) = 0 → carry b (H - 4) = 0) ∧
  b 4 = (nextColumns b H 4 - 9) + 9 * carry b (H - 4) ∧
  carry b 5 = carry b (H - 4) ∧
  carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 ∧
  carry b (H - 4) = (b 4 + carry b (H - 5)) / 10 ∧
  (nextColumns b H 4 = 18 →
    (fun (a p x y : Nat) =>
(p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3))
      (carry b (H - 4)) (carry b (H - 5))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) b H ∧ (fun (s q : Nat → Nat) (J K : Nat) =>
q 5 = 10 ∧ carry q 6 = 1 ∧ carry q (K - 5) = 1 ∧
  carry s (J - 6) = 1 ∧
  ((q 4 = 7 ∧ s 4 = 13 ∧ s 5 = 4 ∧ carry s 6 = 0) ∨
   (q 4 = 16 ∧ s 4 = 17 ∧ s 5 = 14 ∧ carry s 6 = 1))) s q J K) b s q u H J K L ∧
    (s 5 = 4 → b 5 = 9 * carry b (H - 5) ∧
      carry b 6 = carry b (H - 5) ∧ s 6 ≤ 10) ∧
    (fun (s5 s6 q6 u6 z x y : Nat) =>
(s5 = 4 ∧ s6 = 10 ∧ q6 = 0 ∧ u6 = 1 ∧ z = 0 ∧ x = 0) ∨
  (s5 = 4 ∧ s6 = 9 ∧ q6 = 9 ∧ u6 = z ∧ y = z ∧ x = 1) ∨
  (s5 = 14 ∧ s6 = 9 ∧ q6 = 0 ∧ u6 = 1 ∧ z = 0 ∧ x = 1) ∨
  (s5 = 14 ∧ s6 = 14 ∧ q6 = 9 ∧ u6 = z ∧ y = z ∧ x = 0)) (s 5) (s 6) (q 6) (u 6)
      (carry q (K - 6)) (carry s (J - 7)) (carry q (K - 7)) ∧
    (u 6 = 0 → carry u (L - 7) = 1) := by
  exact physical_ten_eight_eight_sixth_ancestors b s q u H J K L hb hs hq hu hH hJH hGrowB hBS hPrior hSmall

#print axioms P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorPhysical.physical_ten_eight_eight_sixth_ancestors
