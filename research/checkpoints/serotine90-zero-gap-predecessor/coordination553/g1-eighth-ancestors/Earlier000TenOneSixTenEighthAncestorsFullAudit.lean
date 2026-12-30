import P196.Direct196Nongrowth.Earlier000TenOneSixTenEighthAncestors

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhAncestors
open P196.Direct196Nongrowth.Earlier000TenOneSixTenEighthAncestors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : AncestorHistory s q u J K L)
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hOldPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 11)
    (hSeventh : SixTenAncestorSeventhPorts s q J K)
    (hcU : carry u L = 0) (hUL8 : carry u 8 = 0)
    (hUB8 : carry u (L - 8) = 1)
    (hVB8 : carry (nextColumns u L) (L - 8) = 1) :
    (AncestorHistory s q u J K L ∧ TenElevenGrowingPorts b H ∧
      SixTenAncestorSeventhPorts s q J K) ∧
    SixTenAncestorEighthPorts b s q u H J K := by
  exact physical_ten_one_six_ten_eighth_ancestors b s q u H J K L
    hb hs hq hu hH hJH hHistory hGrowB hBS hOldPorts hS4 hS5 hSeventh
    hcU hUL8 hUB8 hVB8

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : (3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    ((fun (q : Nat → Nat) (K : Nat) =>
carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) q K) ∧ ((fun (s : Nat → Nat) (J : Nat) =>
carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1) s J)))
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hOldPorts : (nextColumns b H 3 = 11 ∧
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
  nextColumns b H 5 ≤ nextColumns b H 4 + 1))
    (hS4 : s 4 = 12) (hS5 : s 5 = 11)
    (hSeventh : (q 6 = 1 + 9 * carry q (K - 6) ∧
  carry q 7 = carry q (K - 6) ∧
  q 7 = 8 + 9 * carry q (K - 7) ∧
  carry q 8 = carry q (K - 7) ∧ carry s 7 = 1 ∧
  ((s 6 = 10 ∧ q 6 = 1 ∧ carry s (J - 7) = 0 ∧
    s 7 = 3 ∧ q 7 = 8 ∧ carry s (J - 8) = 1) ∨
  (s 6 = 10 ∧ q 6 = 1 ∧ carry s (J - 7) = 0 ∧
    s 7 = 8 ∧ q 7 = 17 ∧ carry s (J - 8) = 0) ∨
  (s 6 = 14 ∧ q 6 = 10 ∧ carry s (J - 7) = 1 ∧
    s 7 = 13 ∧ q 7 = 8 ∧ carry s (J - 8) = 1))))
    (hcU : carry u L = 0) (hUL8 : carry u 8 = 0)
    (hUB8 : carry u (L - 8) = 1)
    (hVB8 : carry (nextColumns u L) (L - 8) = 1) :
    ((3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    ((fun (q : Nat → Nat) (K : Nat) =>
carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) q K) ∧ ((fun (s : Nat → Nat) (J : Nat) =>
carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1) s J)) ∧ (nextColumns b H 3 = 11 ∧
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
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) ∧ (q 6 = 1 + 9 * carry q (K - 6) ∧
  carry q 7 = carry q (K - 6) ∧
  q 7 = 8 + 9 * carry q (K - 7) ∧
  carry q 8 = carry q (K - 7) ∧ carry s 7 = 1 ∧
  ((s 6 = 10 ∧ q 6 = 1 ∧ carry s (J - 7) = 0 ∧
    s 7 = 3 ∧ q 7 = 8 ∧ carry s (J - 8) = 1) ∨
  (s 6 = 10 ∧ q 6 = 1 ∧ carry s (J - 7) = 0 ∧
    s 7 = 8 ∧ q 7 = 17 ∧ carry s (J - 8) = 0) ∨
  (s 6 = 14 ∧ q 6 = 10 ∧ carry s (J - 7) = 1 ∧
    s 7 = 13 ∧ q 7 = 8 ∧ carry s (J - 8) = 1)))) ∧
    (9 ≤ H ∧ b 5 = 8 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  ((s 7 = 3 ∧ (fun (b : Nat → Nat) (H C D : Nat) => b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b H 2 1 ∧ s 8 ≤ 11 ∧
      (fun (a v w x y z : Nat) => (a = 9 ∧ v = 9 ∧ w = 17 + y ∧ x = 1 ∧ z = y) ∨
  (a = 10 ∧ v = 1 ∧ w = 9 ∧ x = 1 ∧ y = 0)) (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8)) (carry q (K - 9))) ∨
   (s 7 = 8 ∧ (fun (b : Nat → Nat) (H C D : Nat) => b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b H 2 6 ∧ 5 ≤ s 8 ∧ s 8 ≤ 16 ∧
      (fun (a v w x y : Nat) => (a = 7 ∧ v = 15 ∧ w = 14 ∧ x = 1 ∧ y = 1) ∨
  (a = 8 ∧ v = 16 ∧ w = 15 ∧ x = 0 ∧ y = 1) ∨
  (a = 8 ∧ v = 17 ∧ w = 16 ∧ x = 1 ∧ y = 1) ∨
  (a = 9 ∧ v = 18 ∧ w = 17 ∧ x = 0 ∧ y = 1)) (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8))) ∨
   (s 7 = 13 ∧ (fun (b : Nat → Nat) (H C D : Nat) => b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b H 6 7 ∧ 6 ≤ s 8 ∧ s 8 ≤ 17 ∧
      (fun (a v w x y z : Nat) => (a = 10 ∧ v = 1 ∧ w = 9 ∧ x = 0 ∧ y = 0) ∨
  (a = 12 ∧ v = 6 ∧ w = 14 ∧ x = 1 ∧ y = 0) ∨
  (a = 13 ∧ v = 7 ∧ w = 15 ∧ x = 0 ∧ y = 0) ∨
  (a = 13 ∧ v = 8 ∧ w = 16 ∧ x = 1 ∧ y = 0) ∨
  (a = 14 ∧ v = 9 ∧ w = 17 + y ∧ x = 0 ∧ z = y) ∨
  (a = 14 ∧ v = 10 ∧ w = 9 ∧ x = 1 ∧ y = 1) ∨
  (a = 17 ∧ v = 15 ∧ w = 14 ∧ x = 0 ∧ y = 1) ∨
  (a = 17 ∧ v = 16 ∧ w = 15 ∧ x = 1 ∧ y = 1)) (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8)) (carry q (K - 9))))) := by
  exact physical_ten_one_six_ten_eighth_ancestors b s q u H J K L
    hb hs hq hu hH hJH hHistory hGrowB hBS hOldPorts hS4 hS5 hSeventh
    hcU hUL8 hUB8 hVB8

#print axioms P196.Direct196Nongrowth.Earlier000TenOneSixTenEighthAncestors.physical_ten_one_six_ten_eighth_ancestors
