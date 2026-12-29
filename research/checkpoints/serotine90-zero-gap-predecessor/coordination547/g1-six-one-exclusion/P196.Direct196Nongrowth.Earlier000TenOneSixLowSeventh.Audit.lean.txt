import P196.Direct196Nongrowth.Earlier000TenOneSixLowSeventh

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000TenOneSixLowSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

example
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hK : 8 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0) (hU6 : u 6 = 4) :
    q 6 = 0 ∧ carry q (K - 6) = 0 ∧ carry q 7 = 0 ∧ u 7 ≤ 10 := by
  exact physical_four_four_growing_seventh q u K L hq hK hLK hGrow hMap hQ5 hQL6 hU6

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 8 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hU6 : u 6 = 4) (hV6 : nextColumns u L 6 = 10)
    (hR6 : nextColumns (nextColumns u L) L 6 = 0)
    (hUB7 : carry u (L - 7) = 1)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 1)
    (hUpper : u 7 ≤ 10) :
    let v := nextColumns u L
    let r := nextColumns v L
    u 7 = 9 ∧ v 7 = 9 ∧ r 7 = 9 ∧ nextColumns r L 7 = 9 ∧
      NeutralFlatState u L 8 := by
  exact physical_six_one_seventh_neutral u L hu hL hcU hcV hcR hU6 hV6 hR6 hUB7 hVB7 hRB7 hUpper

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 8 ≤ N)
    (hG6 : g 6 = 1) (hG7 : g 7 = 9) (hGrow : carry g N = 1)
    (hEB7 : carry (nextColumns g N) ((N + 1) - 7) = 0) : False := by
  exact physical_one_nine_growing_terminal_impossible g N hg hN hG6 hG7 hGrow hEB7

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 8 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hU6 : u 6 = 4) (hV6 : nextColumns u L 6 = 10)
    (hR6 : nextColumns (nextColumns u L) L 6 = 0)
    (hUB7 : carry u (L - 7) = 1)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 1)
    (hUpper : u 7 ≤ 10) :
    let v := nextColumns u L
    let r := nextColumns v L
    u 7 = 9 ∧ v 7 = 9 ∧ r 7 = 9 ∧ nextColumns r L 7 = 9 ∧
      (carry u 8 = 0 ∧ carry v 8 = 1 ∧ carry r 8 = 0 ∧
       carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 1) := by
  simpa only [NeutralFlatState] using
    physical_six_one_seventh_neutral u L hu hL hcU hcV hcR hU6 hV6 hR6 hUB7 hVB7 hRB7 hUpper

#print axioms physical_four_four_growing_seventh
#print axioms physical_six_one_seventh_neutral
#print axioms physical_one_nine_growing_terminal_impossible
