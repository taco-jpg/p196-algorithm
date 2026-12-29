import P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hUBack : 0 = (a + x) / 10)
    (hVBack : 1 = (b + y) / 10)
    (hRBack : 0 = (c + z) / 10)
    (hUV : b = a % 10 + (a + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)  :
    a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
  exact flat_sixth_four_candidates a b c x y z hx hy hUBack hVBack hRBack hUV hVR

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hULow5 : carry u 5 = 0)
    (hVLow5 : carry (nextColumns u L) 5 = 0)
    (hUBack5 : carry u (L - 5) = 0)
    (hVBack5 : carry (nextColumns u L) (L - 5) = 1)
    (hRBack5 : carry (nextColumns (nextColumns u L) L) (L - 5) = 0)  :
    u 5 = 4 ∨ u 5 = 5 ∨ u 5 = 6 ∨ u 5 = 7 := by
  exact physical_flat_sixth_four_candidates u L hu hL hcU hcV hULow5 hVLow5 hUBack5 hVBack5 hRBack5

#print axioms P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates.flat_sixth_four_candidates
#print axioms P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates.physical_flat_sixth_four_candidates
