import P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth
open P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L 3) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : nextColumns (nextColumns (nextColumns u L) L) L 4 = 4)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 9) :
    NineThirteenFourUpstream u L := by
  exact physical_nine_thirteen_four_sixth_ports u L hu hL hcU hcV hcR hState hU3 hG3 hG4 hG5

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns u L
       let r := nextColumns v L
       carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
       carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1)) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : nextColumns (nextColumns (nextColumns u L) L) L 4 = 4)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 9) :
    ((fun (u : Nat → Nat) (L : Nat) =>
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) u L) := by
  exact physical_nine_thirteen_four_sixth_ports u L hu hL hcU hcV hcR hState hU3 hG3 hG4 hG5

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : NineThirteenAncestorFifth s q u J K)
    (hBounds : SevenSixthAncestorBounds s q u)
    (hU4 : u 4 = 7) (hU5 : u 5 = 8) :
    AncestorHistory s q u J K L ∧ NineThirteenAncestorFifth s q u J K ∧
    SevenSixthAncestorBounds s q u ∧ NineThirteenFourAncestorSixth s q u J K := by
  exact physical_nine_thirteen_four_ancestor_sixth s q u J K L hs hq hJ hHistory hPrior hBounds hU4 hU5

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hHistory : ((fun (s q u : Nat → Nat) (J K L : Nat) =>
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
    carry s (J - 3) = 1)) s q u J K L))
    (hPrior : ((fun (s q u : Nat → Nat) (J K : Nat) =>
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x z low : Nat) =>
  (a = 7 ∧ q = 4 ∧ s = 11 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
  (a = 7 ∧ q = 13 ∧ s = 16 ∧ x = 1 ∧ z = 0 ∧ low = 1) ∨
  (a = 8 ∧ q = 5 ∧ s = 12 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
  (a = 8 ∧ q = 14 ∧ s = 16 ∧ x = 1 ∧ z = 1 ∧ low = 1)) (u 4) (q 4) (s 4) (carry q (K - 4)) (carry s (J - 5)) (carry q 5))) s q u J K))
    (hBounds : ((fun (s q u : Nat → Nat) =>
  u 4 = 7 →
    5 ≤ u 5 ∧
    ((q 4 = 4 ∧ s 4 = 11 ∧ 10 ≤ s 5 ∧ s 5 ≤ 12) ∨
     (q 4 = 13 ∧ s 4 = 16 ∧ 6 ≤ s 5 ∧ s 5 ≤ 8))) s q u))
    (hU4 : u 4 = 7) (hU5 : u 5 = 8) :
    ((fun (s q u : Nat → Nat) (J K L : Nat) =>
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
    carry s (J - 3) = 1)) s q u J K L) ∧ ((fun (s q u : Nat → Nat) (J K : Nat) =>
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  ((fun (a q s x z low : Nat) =>
  (a = 7 ∧ q = 4 ∧ s = 11 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
  (a = 7 ∧ q = 13 ∧ s = 16 ∧ x = 1 ∧ z = 0 ∧ low = 1) ∨
  (a = 8 ∧ q = 5 ∧ s = 12 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
  (a = 8 ∧ q = 14 ∧ s = 16 ∧ x = 1 ∧ z = 1 ∧ low = 1)) (u 4) (q 4) (s 4) (carry q (K - 4)) (carry s (J - 5)) (carry q 5))) s q u J K) ∧
    ((fun (s q u : Nat → Nat) =>
  u 4 = 7 →
    5 ≤ u 5 ∧
    ((q 4 = 4 ∧ s 4 = 11 ∧ 10 ≤ s 5 ∧ s 5 ≤ 12) ∨
     (q 4 = 13 ∧ s 4 = 16 ∧ 6 ≤ s 5 ∧ s 5 ≤ 8))) s q u) ∧ ((fun (s q u : Nat → Nat) (J K : Nat) =>
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))) s q u J K) := by
  exact physical_nine_thirteen_four_ancestor_sixth s q u J K L hs hq hJ hHistory hPrior hBounds hU4 hU5

#print axioms physical_nine_thirteen_four_sixth_ports
#print axioms physical_nine_thirteen_four_ancestor_sixth
