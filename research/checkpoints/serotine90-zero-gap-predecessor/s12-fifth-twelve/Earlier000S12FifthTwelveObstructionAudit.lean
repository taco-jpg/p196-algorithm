import P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (e c : Nat → Nat) (K L : Nat)
    (he : Admissible K e) (hc : Admissible L c)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrow : carry e K = 1)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hHead : e 0 = 12) (hE4 : e 4 = 9)
    (hLow5 : carry e 5 = 1)
    (hBack5E : carry e (K - 5) = 0)
    (hBack5C : carry c (L - 5) = 0) :
  False := by
  exact growing_nine_tail_obstruction e c K L he hc hK hLK hGrow hMapE hHead hE4 hLow5 hBack5E hBack5C

#print axioms P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction.growing_nine_tail_obstruction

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
  ((fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) r c e L K a ∧ nextColumns r L 4 ≠ 10) ∧
    nextColumns r L 4 ≠ 12 := by
  exact physical_s12_fifth_ne_twelve e c r K L a he hc hr hK hLK hGrowE hFlatC hFlatR hMapE hMapC hForced hHeadE

#print axioms P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction.physical_s12_fifth_ne_twelve

