import P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
open P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example (r c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hrBack : 0 = (r + x) / 10)
    (hcBack : 0 = (c + y) / 10)
    (hrEmit : 10 + 10 * ((r + 1) / 10) = 2 * r + 1 + x)
    (hcEmit : r + 10 * ((c + 1) / 10) = 2 * c + 1 + y) :
  r = 4 ∧ c = 1 := by
  exact two_flat_ten_forces_one r c x y hx hy hrBack hcBack hrEmit hcEmit

#print axioms P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction.two_flat_ten_forces_one

example (e : Nat → Nat) (K : Nat) (he : Admissible K e)
    (hK : 5 ≤ K) (hGrow : carry e K = 1)
    (hThird : e 3 = 3 + 9 * carry e (K - 3)) :
  2 ≤ nextColumns e K 4 := by
  exact growing_forced_fourth_lower_two e K he hK hGrow hThird

#print axioms P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction.growing_forced_fourth_lower_two

example (e c r : Nat → Nat) (K L a : Nat)
    (he : Admissible K e) (hc : Admissible L c) (hr : Admissible L r)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowE : carry e K = 1) (hFlatC : carry c L = 0)
    (hFlatR : carry r L = 0)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hMapC : ∀ i, i < L → nextColumns c L i = r i)
    (hForced : S12ForcedThreeOlderPorts r c e L K a) :
  S12ForcedThreeOlderPorts r c e L K a ∧ nextColumns r L 4 ≠ 10 := by
  exact physical_s12_fifth_ne_ten e c r K L a he hc hr hK hLK hGrowE hFlatC hFlatR hMapE hMapC hForced

#print axioms P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction.physical_s12_fifth_ne_ten
