import SeventeenOneU26OneNine27Bounds29

open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hV : 29 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA27 : A 27 = 9) (hP27 : P 27 = 9)
    (hAl27 : carry A 27 = 0) (hAh27 : carry A (V - 27) = 1)
    (hPl27 : carry P 27 = 1) (hPh27 : carry P (W - 27) = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hU26 : U 26 = 1) (hT26 : T U L 26 = 4)
    (hU27 : U 27 = 9) (hT27 : T U L 27 = 9)
    (hUh28 : carry U (L - 28) = 1)
    (hTh28 : carry (T U L) (L - 28) = 0)
    (hRh28 : carry (R U L) (L - 28) = 0) :
    30 ≤ V ∧ 32 ≤ L ∧ A 28 = U 28 ∧ P 28 + 10 = U 28 ∧
    10 ≤ U 28 ∧ U 28 ≤ 12 ∧ T U L 28 ≤ 4 ∧ R U L 28 ≤ 9 ∧
    carry A (V - 28) = 1 ∧ carry A 29 = 1 ∧
    carry P (W - 28) = 0 ∧ carry P 29 = 0 ∧
    P 29 ≤ U 28 ∧ U 29 ≤ U 28 :=
  P196.Research.SeventeenOneU26OneNine27Bounds29.same_nine27_bounds29
    A P U V W L hA hP hU hT hR hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA27 hP27 hAl27 hAh27 hPl27 hPh27 hcU hcT hU26 hT26 hU27 hT27 hUh28 hTh28 hRh28

#print axioms P196.Research.SeventeenOneU26OneNine27Bounds29.same_nine27_bounds29

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    30 ≤ V ∧ 32 ≤ L ∧ A 28 = U 28 ∧ P 28 + 10 = U 28 ∧
    10 ≤ U 28 ∧ U 28 ≤ 12 ∧ T U L 28 ≤ 4 ∧ R U L 28 ≤ 9 ∧
    carry A (V - 28) = 1 ∧ carry A 29 = 1 ∧
    carry P (W - 28) = 0 ∧ carry P 29 = 0 ∧
    P 29 ≤ U 28 ∧ U 29 ≤ U 28 :=
  P196.Research.SeventeenOneU26OneNine27Bounds29.same_u26_one_nine27_descending
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine

#print axioms P196.Research.SeventeenOneU26OneNine27Bounds29.same_u26_one_nine27_descending

