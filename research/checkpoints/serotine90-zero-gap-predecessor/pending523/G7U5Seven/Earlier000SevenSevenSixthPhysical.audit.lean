import P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ0 : q 0 = 10) (hQ4 : q 4 = 0) (hLow5 : carry q 5 = 0) (hU5 : u 5 = 7)  :
    (q 5 = 7 ∨ q 5 = 16) ∧ 6 ≤ u 6 ∧
    (u 6 = 6 → 8 ≤ K ∧ q 5 = 16 ∧ q 6 = 9 ∧
      carry q (K - 7) = 0 ∧ 9 ≤ u 7) := by
  exact physical_growing_seven_next_ports q u K L hq hK hLK hGrow hMap hQ0 hQ4 hLow5 hU5

example
    (u g : Nat → Nat) (L : Nat) (hu : Admissible L u) (hg : Admissible L g)
    (hL : 8 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hMapG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hGrow : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hHead : g 0 ≠ 9) (hState : (let v := nextColumns u L
  let r := nextColumns v L
  let e := nextColumns g L
  let b := nextColumns e (L + 1)
  carry u 5 = 0 ∧ carry v 5 = 0 ∧ carry r 5 = 1 ∧
  carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
  g 4 = 11 ∧ carry g 5 = 1 ∧ carry e 5 = 1 ∧ carry b 5 = 1))
    (hEBack5 : carry (nextColumns g L) (L - 4) = 0)
    (hU5 : u 5 = 7) (hU6 : 6 ≤ u 6) (hRaise : u 6 = 6 → 9 ≤ u 7)
    (hD5 : nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) 5 ≤ 9)
    (hD6 : nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) 6 ≤ 9)  :
    False := by
  exact physical_seven_seven_sixth_impossible u g L hu hg hL hcU hcV hcR hMapG hGrow hcE hcB hHead hState hEBack5 hU5 hU6 hRaise hD5 hD6

#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical.physical_growing_seven_next_ports
#print axioms P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical.physical_seven_seven_sixth_impossible
