import SeventeenAncestor24

open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenAncestor24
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
    (hP23low : 5 ≤ P 23) (hP23high : P 23 ≤ 8)
    (hPl23 : carry P 23 = 1) :
    25 ≤ V ∧ 27 ≤ L ∧
    A 23 = P 23 - 3 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) ∧ carry P 24 = 0 ∧
    P 23 ≤ P 24 + 4 ∧ P 24 ≤ P 23 + 7 ∧
    U 24 = P 24 % 10 + P 23 + carry P (W - 24) ∧
    P 23 + 1 ≤ U 24 ∧ U 24 ≤ P 23 + 10 :=
  same_seventeen_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA22 hAl23 hP23low hP23high hPl23

#print axioms same_seventeen_ancestor24
