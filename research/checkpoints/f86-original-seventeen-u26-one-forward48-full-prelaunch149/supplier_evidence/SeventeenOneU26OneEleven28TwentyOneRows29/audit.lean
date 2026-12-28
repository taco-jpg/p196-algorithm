import SeventeenOneU26OneEleven28TwentyOneRows29
namespace P196.Research.ElevenRows29Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneEleven28TwentyOneRows29
set_option autoImplicit false
set_option Elab.async false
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) : U 28 = 11 →
    (Q U L 28,(U 29,T U L 29,R U L 29,Q U L 29,carry U (L - 30),
      carry (T U L) (L - 30),carry (R U L) (L - 30))) ∈ [
    (11,(4,9,9,18,0,1,0)),
    (11,(5,11,3,7,0,1,1)),
    (11,(5,12,4,8,1,0,0)),
    (11,(6,14,8,16,1,0,0)),
    (11,(6,14,8,17,1,0,1)),
    (11,(6,14,9,18,1,1,0)),
    (11,(9,9,9,18,0,1,0)),
    (12,(7,15,11,2,0,1,0)),
    (12,(7,15,11,3,0,1,1)),
    (12,(7,16,13,6,1,1,0)),
    (12,(8,17,15,11,0,1,1)),
    (12,(8,18,16,12,1,0,0)),
    (12,(8,18,17,15,1,1,1)),
    (13,(9,0,0,0,1,0,0)),
    (13,(9,0,0,1,1,0,1)),
    (13,(9,0,1,2,1,1,0)),
    (13,(10,2,5,10,1,1,0)),
    (13,(10,2,5,11,1,1,1)),
    (13,(11,3,7,14,0,1,0)),
    (13,(11,3,7,15,0,1,1)),
    (13,(11,4,8,16,1,0,0))
  ] := by
  exact same_u26_one_eleven28_twentyone_rows29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
#print axioms same_u26_one_eleven28_twentyone_rows29
end P196.Research.ElevenRows29Audit
