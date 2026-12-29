import P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hFull : (let v := nextColumns u L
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
  14 + 10 * ((r 3) / 10 + 1) = 2 * (r 3) + (carry r (L - 4))) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ 14 ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ 14 = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)))
    (hPorts : (((u 3) = 13 ∧ (nextColumns u L 3) = 7 ∧ (nextColumns (nextColumns u L) L 3) = 16 ∧ 14 = 13 ∧ (carry u (L - 4)) = 1 ∧ (carry (nextColumns u L) (L - 4)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (nextColumns u L 3) = 8 ∧ (nextColumns (nextColumns u L) L 3) = 17 ∧ 14 = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry (nextColumns u L) (L - 4)) = 0 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 0) ∨
    ((u 3) = 14 ∧ (nextColumns u L 3) = 8 ∧ (nextColumns (nextColumns u L) L 3) = 17 ∧ 14 = 15 ∧ (carry u (L - 4)) = 0 ∧ (carry (nextColumns u L) (L - 4)) = 0 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (nextColumns u L 3) = 8 ∧ (nextColumns (nextColumns u L) L 3) = 18 ∧ 14 = 16 ∧ (carry u (L - 4)) = 0 ∧ (carry (nextColumns u L) (L - 4)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 0))) :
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
  14 + 10 * ((r 3) / 10 + 1) = 2 * (r 3) + (carry r (L - 4))) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ 14 ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ 14 = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)) ∧
    (((u 3) = 13 ∧ (nextColumns u L 3) = 7 ∧ (nextColumns (nextColumns u L) L 3) = 16 ∧ 14 = 13 ∧ (carry u (L - 4)) = 1 ∧ (carry (nextColumns u L) (L - 4)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (nextColumns u L 3) = 8 ∧ (nextColumns (nextColumns u L) L 3) = 17 ∧ 14 = 14 ∧ (carry u (L - 4)) = 0 ∧ (carry (nextColumns u L) (L - 4)) = 0 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 0) ∨
    ((u 3) = 14 ∧ (nextColumns u L 3) = 8 ∧ (nextColumns (nextColumns u L) L 3) = 17 ∧ 14 = 15 ∧ (carry u (L - 4)) = 0 ∧ (carry (nextColumns u L) (L - 4)) = 0 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 1) ∨
    ((u 3) = 14 ∧ (nextColumns u L 3) = 8 ∧ (nextColumns (nextColumns u L) L 3) = 18 ∧ 14 = 16 ∧ (carry u (L - 4)) = 0 ∧ (carry (nextColumns u L) (L - 4)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 4)) = 0)) ∧
    u 4 ≤ 1 ∧ nextColumns u L 4 ≤ 4 := by
  exact physical_high_fourteen_fifth_small u L hu hL hcU hcV hFull hPorts

#print axioms physical_high_fourteen_fifth_small
