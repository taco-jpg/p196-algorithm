import SeventeenOneNineNineAncestor26
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineAncestor26
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) :
    27 ≤ V ∧ 29 ≤ L ∧
    ((P 25 = 2 ∧ A 25 = 1 + 9 * carry A (V - 25) ∧
      carry A 26 = carry A (V - 25) ∧ carry P 26 = 0 ∧ P 26 ≤ 11 ∧
      U 26 = P 26 % 10 + 2 + carry P (W - 26)) ∨
     (P 25 = 11 ∧ A 25 = 9 ∧ carry A (V - 24) = 0 ∧
      carry A (V - 25) = 1 ∧ carry A (V - 26) = 1 ∧
      carry A 26 = 0 ∧ carry P 26 = 1 ∧ P 26 = A 26 % 10 ∧ P 26 ≤ 9 ∧
      U 26 = (P 26 + 1) % 10 + 1 + carry P (W - 26))) := same_one_nine_nine_ancestor26 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25

#print axioms same_one_nine_nine_ancestor26
