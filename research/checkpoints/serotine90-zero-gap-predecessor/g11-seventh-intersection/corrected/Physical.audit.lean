import P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatPhysical
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatScalar
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u : Nat → Nat) (L g5 g6 : Nat)
    (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hSixth : ElevenElevenSixthCases u L g5)
    (hU6 : (g5 = 7 → u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) ∧
      (g5 = 16 → u 6 = 7 ∨ u 6 = 8 ∨ u 6 = 9))
    (hG6 : (g5 = 7 → g6 = 2 ∨ g6 = 7 ∨ g6 = 8 ∨ g6 = 9 ∨
        g6 = 11 ∨ g6 = 16 ∨ g6 = 17 ∨ g6 = 18) ∧
      (g5 = 16 → g6 = 2 ∨ g6 = 7 ∨ g6 = 8 ∨ g6 = 11 ∨
        g6 = 16 ∨ g6 = 17 ∨ g6 = 18))
    (hMapG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = g6)
    (hNotTwo : g5 = 7 → g6 ≠ 2) :
    ElevenElevenSeventhFlatResult u L g5 g6 := by
  exact physical_eleven_eleven_seventh_flat_intersection u L g5 g6 hu hL hcU hcV hcR hSixth hU6 hG6 hMapG6 hNotTwo

example
    (u : Nat → Nat) (L g5 g6 : Nat)
    (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hSixth : ElevenElevenSixthCases u L g5)
    (hU6 : (g5 = 7 → u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) ∧
      (g5 = 16 → u 6 = 7 ∨ u 6 = 8 ∨ u 6 = 9))
    (hG6 : (g5 = 7 → g6 = 2 ∨ g6 = 7 ∨ g6 = 8 ∨ g6 = 9 ∨
        g6 = 11 ∨ g6 = 16 ∨ g6 = 17 ∨ g6 = 18) ∧
      (g5 = 16 → g6 = 2 ∨ g6 = 7 ∨ g6 = 8 ∨ g6 = 11 ∨
        g6 = 16 ∨ g6 = 17 ∨ g6 = 18))
    (hMapG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = g6)
    (hNotTwo : g5 = 7 → g6 ≠ 2) :
    (let v := nextColumns u L
  let r := nextColumns v L
  ((fun (u : Nat → Nat) (L g5 : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  (g5 = 7 ∧ u 5 = 5 ∧ v 5 = 11 ∧ r 5 = 3 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0) ∨
  (g5 = 16 ∧ u 5 = 6 ∧ v 5 = 13 ∧ r 5 = 7 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 1)) u L g5) ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 0 ∧
  ((g5 = 7 ∧ ((fun (a b c d x y z : Nat) =>
(a = 5 ∧ b = 11 ∧ c = 3 ∧ d = 7 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 5 ∧ b = 11 ∧ c = 4 ∧ d = 8 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
    (a = 5 ∧ b = 11 ∧ c = 4 ∧ d = 9 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
    (a = 6 ∧ b = 12 ∧ c = 5 ∧ d = 11 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 6 ∧ b = 13 ∧ c = 8 ∧ d = 16 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
    (a = 6 ∧ b = 13 ∧ c = 8 ∧ d = 17 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
    (a = 7 ∧ b = 14 ∧ c = 9 ∧ d = 18 ∧ x = 0 ∧ y = 0 ∧ z = 0)) (u 6) (v 6) (r 6) g6
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7)))) ∨
   (g5 = 16 ∧ ((fun (a b c d x y z : Nat) =>
(a = 7 ∧ b = 15 ∧ c = 11 ∧ d = 2 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
    (a = 8 ∧ b = 16 ∧ c = 13 ∧ d = 7 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 8 ∧ b = 16 ∧ c = 14 ∧ d = 8 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (a = 8 ∧ b = 17 ∧ c = 15 ∧ d = 11 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 9 ∧ b = 18 ∧ c = 18 ∧ d = 16 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
    (a = 9 ∧ b = 18 ∧ c = 18 ∧ d = 17 ∧ x = 0 ∧ y = 1 ∧ z = 1)) (u 6) (v 6) (r 6) g6
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))) ∧ g6 ≠ 18))) := by
  exact physical_eleven_eleven_seventh_flat_intersection u L g5 g6 hu hL hcU hcV hcR hSixth hU6 hG6 hMapG6 hNotTwo

#print axioms physical_eleven_eleven_seventh_flat_intersection
