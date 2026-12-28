import SeventeenOneNineNinePorts26
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNinePorts26
set_option autoImplicit false
set_option Elab.async false

example
    (pbase p k n u : Nat)
    (hn : n ≤ 1) (hk : k = (p + n) / 10)
    (hValues : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 9)
    (hFrames : (pbase = 2 ∧ p ≤ 11 ∧ u = p % 10 + 2 + k) ∨
      (pbase = 11 ∧ p ≤ 9 ∧ u = (p + 1) % 10 + 1 + k)) :
    (pbase = 2 ∧ (
      (p = 0 ∧ u = 2 ∧ k = 0) ∨
      (p = 1 ∧ u = 3 ∧ k = 0) ∨
      (p = 2 ∧ u = 4 ∧ k = 0) ∨
      (p = 7 ∧ u = 9 ∧ k = 0) ∨
      (p = 10 ∧ u = 3 ∧ k = 1) ∨
      (p = 11 ∧ u = 4 ∧ k = 1))) ∨
    (pbase = 11 ∧ (
      (p = 0 ∧ u = 2 ∧ k = 0) ∨
      (p = 1 ∧ u = 3 ∧ k = 0) ∨
      (p = 2 ∧ u = 4 ∧ k = 0) ∨
      (p = 7 ∧ u = 9 ∧ k = 0) ∨
      (p = 9 ∧ u = 1 ∧ k = 0) ∨
      (p = 9 ∧ u = 2 ∧ k = 1))) := two_family26_ports pbase p k n u hn hk hValues hFrames

#print axioms two_family26_ports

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
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hUValues : U 26 = 1 ∨ U 26 = 2 ∨ U 26 = 3 ∨ U 26 = 4 ∨ U 26 = 9) :
    27 ≤ V ∧ 29 ≤ L ∧ (
    (P 25 = 2 ∧ (
      (P 26 = 0 ∧ U 26 = 2 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 1 ∧ U 26 = 3 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 2 ∧ U 26 = 4 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 7 ∧ U 26 = 9 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 10 ∧ U 26 = 3 ∧ carry P (W - 26) = 1) ∨
      (P 26 = 11 ∧ U 26 = 4 ∧ carry P (W - 26) = 1))) ∨
    (P 25 = 11 ∧ (
      (P 26 = 0 ∧ U 26 = 2 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 1 ∧ U 26 = 3 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 2 ∧ U 26 = 4 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 7 ∧ U 26 = 9 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 9 ∧ U 26 = 1 ∧ carry P (W - 26) = 0) ∨
      (P 26 = 9 ∧ U 26 = 2 ∧ carry P (W - 26) = 1)))) := same_one_nine_nine_ports26 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hUValues

#print axioms same_one_nine_nine_ports26

