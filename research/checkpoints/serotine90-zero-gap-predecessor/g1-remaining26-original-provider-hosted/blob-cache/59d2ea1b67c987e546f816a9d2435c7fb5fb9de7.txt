import P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (b s : Nat → Nat) (H J : Nat) (hb : Admissible H b)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 12) :
    TenElevenGrowingPorts b H ∧
    ((b 5 = 9 ∧ carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∨ b 5 = 18) ∧
    8 ≤ s 6 := by
  exact physical_twelve_older_sixth_lower b s H J hb hH hJH hGrow hMapB hPorts hS4 hS5

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 12)
    (hSB6 : carry s (J - 6) = 0)
    (hQ5 : q 5 = 5) (hQL6 : carry q 6 = 0)
    (hUB6 : carry u (L - 6) = 0) : False := by
  exact physical_twelve_older_impossible b s q u H J K L hb hs hq hu hH hJH hGrow hMapB hHistory hPorts hS4 hS5 hSB6 hQ5 hQL6 hUB6

example
    (b s : Nat → Nat) (H J : Nat) (hb : Admissible H b)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : ((fun (b : Nat → Nat) (H : Nat) =>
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
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3)) (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) b H))
    (hS4 : s 4 = 12) (hS5 : s 5 = 12) :
    ((fun (b : Nat → Nat) (H : Nat) =>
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
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3)) (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) b H) ∧
    ((b 5 = 9 ∧ carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∨ b 5 = 18) ∧
    8 ≤ s 6 := by
  exact physical_twelve_older_sixth_lower b s H J hb hH hJH hGrow hMapB hPorts hS4 hS5

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hHistory : ((fun (s q u : Nat → Nat) (J K L : Nat) =>
  3 ≤ K ∧ 3 ≤ J ∧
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
    carry s (J - 3) = 1) s J)) s q u J K L))
    (hPorts : ((fun (b : Nat → Nat) (H : Nat) =>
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
    ((fun (a p x y : Nat) =>
  (p = 0 ∧ x = 0 ∧ a = 9 ∧ y = 0) ∨
  (p = 1 ∧ x = 1 ∧ a = 18)) (b 4) (carry b (H - 3)) (carry b (H - 4)) (carry b (H - 5)))) ∧
  nextColumns b H 4 ≤ nextColumns b H 5 + 10 ∧
  nextColumns b H 5 ≤ nextColumns b H 4 + 1) b H))
    (hS4 : s 4 = 12) (hS5 : s 5 = 12)
    (hSB6 : carry s (J - 6) = 0)
    (hQ5 : q 5 = 5) (hQL6 : carry q 6 = 0)
    (hUB6 : carry u (L - 6) = 0) : False := by
  exact physical_twelve_older_impossible b s q u H J K L hb hs hq hu hH hJH hGrow hMapB hHistory hPorts hS4 hS5 hSB6 hQ5 hQL6 hUB6

#print axioms P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical.physical_twelve_older_sixth_lower

#print axioms P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical.physical_twelve_older_impossible
