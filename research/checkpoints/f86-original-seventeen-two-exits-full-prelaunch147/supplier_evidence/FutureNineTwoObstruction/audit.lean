import FutureNineTwoObstruction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.FutureNineTwoObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 0) (hUi : U i = 2) (hTi : T U L i = 6) (hRi : R U L i = 14)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 1) (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1)
    (hRh : carry (R U L) (L - (i + 1)) = 1)
    (hFrame : Frame (Q U L) L i) : False := zero_predecessor_two_row_impossible P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hUi hTi hRi hUl hTl hRl hUh hTh hRh hFrame

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 0) (hUi : U i = 2) (hTi : T U L i = 6) (hRi : R U L i = 14)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 1) (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1)
    (hRh : carry (R U L) (L - (i + 1)) = 1)
    (hFrame : ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)) : False := zero_predecessor_two_row_impossible P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hUi hTi hRi hUl hTl hRl hUh hTh hRh hFrame

#print axioms zero_predecessor_two_row_impossible

