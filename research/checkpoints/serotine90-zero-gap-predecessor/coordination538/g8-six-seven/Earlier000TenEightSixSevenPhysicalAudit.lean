import P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
open P196.Direct196Nongrowth.TerminalTenBadFifth
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow
open P196.Direct196Nongrowth.TerminalTenEightSixthProfiles
open P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 10) (hU5 : u 5 = 7) :
    (AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧
      u 6 ≤ 10 := by
  exact physical_ten_ancestor_seven_upper s q u J K L hq hK hHistory hAncestor hU4 hU5

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 7 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : TenEightUpstream u L)
    (hCase : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 7) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧
    TenEightUpstream u L ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 2 := by
  exact physical_ten_eight_six_seven_collapse s q u J K L hq hu hK hHistory hAncestor hcU hcV hcR hEight hCase

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hResult : TenEightTerminalResult g N)
    (hG5 : g 5 = 6) (hG6 : g 6 ≤ 2) : False := by
  exact physical_ten_eight_six_terminal_impossible g N hg hN hcG hResult hG5 hG6

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K)
    (hHistory : (fun (s q u : Nat → Nat) (J K L : Nat) =>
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
    carry s (J - 3) = 1) s J) s q u J K L)
    (hAncestor : (fun (s q u : Nat → Nat) (J K : Nat) =>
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
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) s q u J K)
    (hU4 : u 4 = 10) (hU5 : u 5 = 7) :
    ((fun (s q u : Nat → Nat) (J K L : Nat) =>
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
      u 6 ≤ 10 := by
  exact physical_ten_ancestor_seven_upper s q u J K L hq hK hHistory hAncestor hU4 hU5

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 7 ≤ K)
    (hHistory : (fun (s q u : Nat → Nat) (J K L : Nat) =>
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
    carry s (J - 3) = 1) s J) s q u J K L)
    (hAncestor : (fun (s q u : Nat → Nat) (J K : Nat) =>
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
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) s q u J K)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : (fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  (fun (u : Nat → Nat) (L g3 g4 : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 8 ∧
  u 4 = 10 ∧ v 4 = 1 ∧ r 4 = 3 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0) u L)
    (hCase : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 7) :
    (fun (s q u : Nat → Nat) (J K L : Nat) =>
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
    carry s (J - 3) = 1) s J) s q u J K L ∧
    (fun (s q u : Nat → Nat) (J K : Nat) =>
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
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) s q u J K ∧
    (fun (u : Nat → Nat) (L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  (fun (u : Nat → Nat) (L g3 g4 : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) u L 10 8 ∧
  u 4 = 10 ∧ v 4 = 1 ∧ r 4 = 3 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0) u L ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 2 := by
  exact physical_ten_eight_six_seven_collapse s q u J K L hq hu hK hHistory hAncestor hcU hcV hcR hEight hCase

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hResult : (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  (fun (g : Nat → Nat) (N : Nat) =>
let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0) g N ∧
  e 4 = 9 ∧ b 4 = 9 ∧ d 4 = 9 ∧
  carry g (N - 4) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1) g N ∧
  g 5 ≤ 15 ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 8 + carry g (N - 5) ∧
  (fun (e b d x y : Nat) =>
(e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0)) (e 5) (b 5) (d 5)
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) ∧
  (fun (g e b d a t x y : Nat) =>
(g = 1 ∧ a = 0 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 6 ∧ a = 0 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 7 ∧ a = 0 ∧ e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (g = 8 ∧ a = 0 ∧ e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (g = 9 ∧ a = 0 ∧ t = 0 ∧ e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0) ∨
  (g = 10 ∧ a = 1 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 15 ∧ a = 1 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1)) (g 5) (e 5) (b 5) (d 5)
    (carry g (N - 5)) (carry g (N - 6))
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))) g N)
    (hG5 : g 5 = 6) (hG6 : g 6 ≤ 2) : False := by
  exact physical_ten_eight_six_terminal_impossible g N hg hN hcG hResult hG5 hG6

#print axioms P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical.physical_ten_ancestor_seven_upper
#print axioms P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical.physical_ten_eight_six_seven_collapse
#print axioms P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical.physical_ten_eight_six_terminal_impossible
