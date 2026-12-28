import SeventeenOneHistory24

namespace P196.Research.SeventeenOneHistory24
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22))
    (hP23 : P 23 = 9) (hPl23 : carry P 23 = 1)
    (hPh23 : carry P (W - 23) = 0) :
    25 ≤ V ∧ 27 ≤ L ∧
    A 23 = 6 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) ∧
    carry P 24 = 1 ∧ carry P (W - 24) = 0 ∧
    5 ≤ P 24 ∧ P 24 ≤ 9 ∧
    U 24 = (P 24 + 1) % 10 + 9 :=
  same_one_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA22 hAl23 hP23 hPl23 hPh23

#print axioms same_one_ancestor24

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22))
    (hP23 : P 23 = 9) (hPl23 : carry P 23 = 1)
    (hPh23 : carry P (W - 23) = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ18 : Q U L 18 = 17) (hQ19 : Q U L 19 = 16)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10)
    (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hU23 : U 23 = 9) (hT23 : T U L 23 = 9) (hR23 : R U L 23 = 0)
    (hUh24 : carry U (L - 24) = 1)
    (hTh24 : carry (T U L) (L - 24) = 1)
    (hRh24 : carry (R U L) (L - 24) = 1) :
    25 ≤ V ∧ 27 ≤ L ∧
    A 23 = 6 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) ∧
    carry P 24 = 1 ∧ carry P (W - 24) = 0 ∧
    ((P 24 = 7 ∧ U 24 = 17 ∧ T U L 24 = 14 ∧ R U L 24 = 9 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 0 ∧ carry (R U L) (L - 25) = 1) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 8 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 0) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 1)) :=
  same_one_correlated24 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA22 hAl23 hP23 hPl23 hPh23 hcU hcT hcR hcQ hB0 hC0 hsmall hQ18 hQ19 hQ20 hQ21 hQ22 hQ23 hU22 hT22 hR22 hU23 hT23 hR23 hUh24 hTh24 hRh24

#print axioms same_one_correlated24

end P196.Research.SeventeenOneHistory24
