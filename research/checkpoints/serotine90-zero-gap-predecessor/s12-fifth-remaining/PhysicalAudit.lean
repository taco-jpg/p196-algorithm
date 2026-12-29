import P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (e c r : Nat → Nat) (K L a : Nat)
    (he : Admissible K e) (hc : Admissible L c) (hr : Admissible L r)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowE : carry e K = 1) (hFlatC : carry c L = 0)
    (hFlatR : carry r L = 0)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hMapC : ∀ i, i < L → nextColumns c L i = r i)
    (hForced : (fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) r c e L K a)
    (hHeadE : e 0 = 12) :
  (((fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) r c e L K a ∧ nextColumns r L 4 ≠ 10) ∧
    nextColumns r L 4 ≠ 12) ∧
    (fun (r c e : Nat → Nat) (L K b : Nat) => (b = 14 ∨ b = 15 ∨ b = 16) →
  9 ≤ K ∧
  (fun (b r c x y : Nat) => (b = 12 ∧ r = 5 ∧ c = 2 ∧ x = 1 ∧ y = 0) ∨
  (b = 14 ∧ r = 6 ∧ c = 2 ∧ x = 1 ∧ y = 1) ∨
  (b = 15 ∧ r = 7 ∧ c = 3 ∧ x = 0 ∧ y = 0) ∨
  (b = 16 ∧ r = 7 ∧ c = 3 ∧ x = 1 ∧ y = 0)) b (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5)) ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧
  (fun (c a eps back inner : Nat) => (c = 3 ∧ a = 0 ∧ back = 0 ∧ (a + eps) / 10 = 0) ∨
  (a = 9 ∧ eps = 1 ∧ inner = back ∧
    c = 2 + back ∧ (a + eps) / 10 = 1)) (c 4) (e 4) (carry e (K - 3))
    (carry e (K - 4)) (carry e (K - 5)) ∧
  carry e 5 = (e 4 + carry e (K - 3)) / 10 ∧
  (e 4 = 0 ∨ e 4 = 9) ∧
  (b = 14 →
    11 ≤ K ∧ e 3 = 12 ∧ e 4 = 9 ∧ carry e (K - 3) = 1 ∧
    carry e (K - 4) = 0 ∧ carry e (K - 5) = 0 ∧
    carry e 5 = 1 ∧ carry c (L - 5) = 1)) r c e L K (nextColumns r L 4) := by
  exact physical_s12_fifth_remaining_ports
    e c r K L a he hc hr hK hLK hGrowE hFlatC hFlatR hMapE hMapC hForced hHeadE

#print axioms P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts.physical_s12_fifth_remaining_ports
