import P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth
open P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete full12 named contract. -/
example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L 3) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : 4 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4)
    (hU4 : u 4 = 7) :
    5 ≤ u 5 := by
  exact physical_thirteen_seven_sixth_lower u L hu hL hcU hcV hcR hState hU3 hG3 hG4 hU4

/-- Complete full12 expanded contract. -/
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
    (hG4 : 4 ≤ nextColumns (nextColumns (nextColumns u L) L) L 4)
    (hU4 : u 4 = 7) :
    5 ≤ u 5 := by
  exact physical_thirteen_seven_sixth_lower u L hu hL hcU hcV hcR hState hU3 hG3 hG4 hU4

/-- Complete full13 named contract. -/
example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : NineThirteenAncestorFifth s q u J K)
    (hBounds : s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1)
    (hLower : u 4 = 7 → 5 ≤ u 5) :
    AncestorHistory s q u J K L ∧
    NineThirteenAncestorFifth s q u J K ∧
    (s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1) ∧
    SevenSixthAncestorBounds s q u := by
  exact physical_thirteen_seven_ancestor_bounds s q u J K L hs hq hJ hHistory hPrior hBounds hLower

/-- Complete full13 expanded contract. -/
example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hHistory : (3 ≤ (K) ∧ 3 ≤ (J) ∧
    (L) = (K) + 1 ∧ (K) = (J) ∧
    (∀ i, i < (L) → nextColumns (q) (K) i = (u) i) ∧
    (∀ i, i < (K) → nextColumns (s) (J) i = (q) i) ∧
    (iterPairs (s) (J) 2).1 = (L) ∧
    (∀ i, i < (L) → (iterPairs (s) (J) 2).2 i = (u) i) ∧
    (carry (q) (K) = 1 ∧ nextWidth (q) (K) = (K)+1 ∧
    (q) 0 = 10 ∧ (q) 1 = 14 ∧ (q) 2 = 9 ∧
    carry (q) 1 = 1 ∧ carry (q) 2 = 1 ∧ carry (q) 3 = 1 ∧
    carry (q) ((K)-1) = 1 ∧ carry (q) ((K)-2) = 0 ∧ carry (q) ((K)-3) = 0) ∧ (carry (s) (J) = 0 ∧ nextWidth (s) (J) = (J) ∧
    (s) 0 = 5 ∧ (s) 1 = 7 ∧ (s) 2 = 4 ∧
    carry (s) 1 = 0 ∧ carry (s) 2 = 0 ∧ carry (s) 3 = 0 ∧
    carry (s) ((J) - 1) = 0 ∧ carry (s) ((J) - 2) = 0 ∧
    carry (s) ((J) - 3) = 1)))
    (hPrior : ((s) 3 = 11 ∧ (q) 3 = 3 ∧ carry (s) 4 = 1 ∧ carry (q) 4 = 0 ∧
  carry (s) ((J) - 4) = 1 ∧ carry (s) 5 = 1 ∧
  carry (q) ((K) - 4) = ((q) 4 + carry (q) ((K) - 5)) / 10 ∧
  (q) 4 + 20 = 2 * (s) 4 + 1 + carry (s) ((J) - 5) ∧
  (u) 4 = (q) 4 % 10 + (3 + carry (q) ((K) - 4)) % 10 ∧
  ((((u) 4) = 7 ∧ ((q) 4) = 4 ∧ ((s) 4) = 11 ∧ (carry (q) ((K) - 4)) = 0 ∧ (carry (s) ((J) - 5)) = 1 ∧ (carry (q) 5) = 0) ∨
  (((u) 4) = 7 ∧ ((q) 4) = 13 ∧ ((s) 4) = 16 ∧ (carry (q) ((K) - 4)) = 1 ∧ (carry (s) ((J) - 5)) = 0 ∧ (carry (q) 5) = 1) ∨
  (((u) 4) = 8 ∧ ((q) 4) = 5 ∧ ((s) 4) = 12 ∧ (carry (q) ((K) - 4)) = 0 ∧ (carry (s) ((J) - 5)) = 0 ∧ (carry (q) 5) = 0) ∨
  (((u) 4) = 8 ∧ ((q) 4) = 14 ∧ ((s) 4) = 16 ∧ (carry (q) ((K) - 4)) = 1 ∧ (carry (s) ((J) - 5)) = 1 ∧ (carry (q) 5) = 1))))
    (hBounds : s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1)
    (hLower : u 4 = 7 → 5 ≤ u 5) :
    (3 ≤ (K) ∧ 3 ≤ (J) ∧
    (L) = (K) + 1 ∧ (K) = (J) ∧
    (∀ i, i < (L) → nextColumns (q) (K) i = (u) i) ∧
    (∀ i, i < (K) → nextColumns (s) (J) i = (q) i) ∧
    (iterPairs (s) (J) 2).1 = (L) ∧
    (∀ i, i < (L) → (iterPairs (s) (J) 2).2 i = (u) i) ∧
    (carry (q) (K) = 1 ∧ nextWidth (q) (K) = (K)+1 ∧
    (q) 0 = 10 ∧ (q) 1 = 14 ∧ (q) 2 = 9 ∧
    carry (q) 1 = 1 ∧ carry (q) 2 = 1 ∧ carry (q) 3 = 1 ∧
    carry (q) ((K)-1) = 1 ∧ carry (q) ((K)-2) = 0 ∧ carry (q) ((K)-3) = 0) ∧ (carry (s) (J) = 0 ∧ nextWidth (s) (J) = (J) ∧
    (s) 0 = 5 ∧ (s) 1 = 7 ∧ (s) 2 = 4 ∧
    carry (s) 1 = 0 ∧ carry (s) 2 = 0 ∧ carry (s) 3 = 0 ∧
    carry (s) ((J) - 1) = 0 ∧ carry (s) ((J) - 2) = 0 ∧
    carry (s) ((J) - 3) = 1)) ∧
    ((s) 3 = 11 ∧ (q) 3 = 3 ∧ carry (s) 4 = 1 ∧ carry (q) 4 = 0 ∧
  carry (s) ((J) - 4) = 1 ∧ carry (s) 5 = 1 ∧
  carry (q) ((K) - 4) = ((q) 4 + carry (q) ((K) - 5)) / 10 ∧
  (q) 4 + 20 = 2 * (s) 4 + 1 + carry (s) ((J) - 5) ∧
  (u) 4 = (q) 4 % 10 + (3 + carry (q) ((K) - 4)) % 10 ∧
  ((((u) 4) = 7 ∧ ((q) 4) = 4 ∧ ((s) 4) = 11 ∧ (carry (q) ((K) - 4)) = 0 ∧ (carry (s) ((J) - 5)) = 1 ∧ (carry (q) 5) = 0) ∨
  (((u) 4) = 7 ∧ ((q) 4) = 13 ∧ ((s) 4) = 16 ∧ (carry (q) ((K) - 4)) = 1 ∧ (carry (s) ((J) - 5)) = 0 ∧ (carry (q) 5) = 1) ∨
  (((u) 4) = 8 ∧ ((q) 4) = 5 ∧ ((s) 4) = 12 ∧ (carry (q) ((K) - 4)) = 0 ∧ (carry (s) ((J) - 5)) = 0 ∧ (carry (q) 5) = 0) ∨
  (((u) 4) = 8 ∧ ((q) 4) = 14 ∧ ((s) 4) = 16 ∧ (carry (q) ((K) - 4)) = 1 ∧ (carry (s) ((J) - 5)) = 1 ∧ (carry (q) 5) = 1))) ∧
    (s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1) ∧
    ((u) 4 = 7 →
    5 ≤ (u) 5 ∧
    (((q) 4 = 4 ∧ (s) 4 = 11 ∧ 10 ≤ (s) 5 ∧ (s) 5 ≤ 12) ∨
     ((q) 4 = 13 ∧ (s) 4 = 16 ∧ 6 ≤ (s) 5 ∧ (s) 5 ≤ 8))) := by
  exact physical_thirteen_seven_ancestor_bounds s q u J K L hs hq hJ hHistory hPrior hBounds hLower

#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth.physical_thirteen_seven_sixth_lower
#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth.physical_thirteen_seven_ancestor_bounds
