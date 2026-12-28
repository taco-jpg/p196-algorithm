import SeventeenOneHistory25

namespace P196.Research.SeventeenOneHistory25
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 25 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA23 : A 23 = 6 + 9 * carry A (V - 23))
    (hAl24 : carry A 24 = carry A (V - 23))
    (hP24 : P 24 = 7 ∨ P 24 = 8) (hPl24 : carry P 24 = 1) :
    26 ≤ V ∧ 28 ≤ L ∧
    A 24 = P 24 - 6 + 9 * carry A (V - 24) ∧
    carry A 25 = carry A (V - 24) ∧ carry P 25 = 0 ∧
    P 24 ≤ P 25 + 7 ∧ P 25 ≤ P 24 + 4 ∧
    U 25 = P 25 % 10 + P 24 + carry P (W - 25) :=
  same_one_ancestor25 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA23 hAl24 hP24 hPl24

#print axioms same_one_ancestor25

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hV : 25 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA23 : A 23 = 6 + 9 * carry A (V - 23))
    (hAl24 : carry A 24 = carry A (V - 23))
    (hPl24 : carry P 24 = 1)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hR23 : R U L 23 = 0)
    (hRows : ((P 24 = 7 ∧ U 24 = 17 ∧ T U L 24 = 14 ∧ R U L 24 = 9 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 0 ∧ carry (R U L) (L - 25) = 1) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 8 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 0) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 1))) :
    26 ≤ V ∧ 28 ≤ L ∧
    A 24 = P 24 - 6 + 9 * carry A (V - 24) ∧
    carry A 25 = carry A (V - 24) ∧ carry P 25 = 0 ∧
    ((P 24 = 7 ∧ (P 25 = 2 ∨ P 25 = 11) ∧
      U 25 = 9 ∧ T U L 25 = 9 ∧ R U L 25 = 9 ∧ Q U L 25 = 9 ∧
      carry U (L - 26) = 0 ∧ carry (T U L) (L - 26) = 0 ∧ carry (R U L) (L - 26) = 1) ∨
     (P 24 = 8 ∧ (P 25 = 1 ∨ P 25 = 10) ∧
      U 25 = 9 ∧ T U L 25 = 9 ∧ R U L 25 = 0 ∧ Q U L 25 = 1 + carry (R U L) (L - 26) ∧
      carry U (L - 26) = 0 ∧ carry (T U L) (L - 26) = 1 ∧ carry (R U L) (L - 25) = 0)) :=
  same_one_correlated25 A P U V W L hA hP hU hT hR hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA23 hAl24 hPl24 hcU hcT hcR hR23 hRows

#print axioms same_one_correlated25

end P196.Research.SeventeenOneHistory25
