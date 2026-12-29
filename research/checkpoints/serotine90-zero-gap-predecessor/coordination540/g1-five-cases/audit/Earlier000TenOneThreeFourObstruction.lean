import P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction

set_option autoImplicit false
set_option Elab.async false

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hcU : carry u L = 0)
    (hQ5 : q 5 = 3) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0)
    (hUL6 : carry u 6 = 1)
    (hUB6 : carry u (L - 6) = 1)
    (hVB6 : carry (nextColumns u L) (L - 6) = 1) : False := by
  exact P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction.physical_qthree_one_one_impossible q u K L hq hu hK hLK hGrow hMap hcU hQ5 hQL6 hQB5 hUL6 hUB6 hVB6

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0)
    (hUL6 : carry u 6 = 1)
    (hVL6 : carry (nextColumns u L) 6 = 0)
    (hUB6 : carry u (L - 6) = 0)
    (hVB6 : carry (nextColumns u L) (L - 6) = 0)
    (hRB6 : carry (nextColumns (nextColumns u L) L) (L - 6) = 0) : False := by
  exact P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction.physical_qfour_zero_triple_impossible q u K L hq hu hK hLK hGrow hMap hcU hcV hQ5 hQL6 hQB5 hUL6 hVL6 hUB6 hVB6 hRB6

#print axioms P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction.physical_qthree_one_one_impossible
#print axioms P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction.physical_qfour_zero_triple_impossible
