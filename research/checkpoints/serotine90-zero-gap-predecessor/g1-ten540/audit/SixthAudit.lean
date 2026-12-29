import P196.Direct196Nongrowth.Earlier000TenOneTenSixth
open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0)
    (hUL6 : carry u 6 = 1)
    (hVL6 : carry (nextColumns u L) 6 = 0)
    (hRL6 : carry (nextColumns (nextColumns u L) L) 6 = 0)
    (hUB6 : carry u (L - 6) = 1)
    (hVB6 : carry (nextColumns u L) (L - 6) = 1)
    (hRB6 : carry (nextColumns (nextColumns u L) L) (L - 6) = 0) :
    q 6 = 9 ∧ u 6 = 14 ∧ nextColumns u L 6 = 9 ∧
    nextColumns (nextColumns u L) L 6 = 9 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 = 18 ∧
    carry u (L - 7) = 0 ∧
    carry (nextColumns u L) (L - 7) = 1 ∧
    carry (nextColumns (nextColumns u L) L) (L - 7) = 0 := by
  exact P196.Direct196Nongrowth.Earlier000TenOneTenSixth.physical_qfour_one_one_eighteen_sixth q u K L hq hu hK hLK hGrow hMap hcU hcV hcR hQ5 hQL6 hQB5 hUL6 hVL6 hRL6 hUB6 hVB6 hRB6

#print axioms P196.Direct196Nongrowth.Earlier000TenOneTenSixth.physical_qfour_one_one_eighteen_sixth
