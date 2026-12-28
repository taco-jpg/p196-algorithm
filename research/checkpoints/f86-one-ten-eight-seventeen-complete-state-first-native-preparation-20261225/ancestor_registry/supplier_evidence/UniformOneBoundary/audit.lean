import UniformOneBoundary
namespace P196.Research.UniformOneBoundaryAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false

example
    (A : Nat → Nat) (V i base : Nat)
    (hi : i < V) (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1)
    (hMatch : (A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i))) : i + 1 < V := by
  exact matched_terminal_room A V i base hi hA0 hGrowA hMatch

#print axioms matched_terminal_room

example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hA0 : A 0 ≤ 9) (hBase : base = 3 ∨ base = 5) (hMatch : (A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)))
    (hPi : P i = 11) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ (Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) (hOne : U (i + 1) = 1) :
    i + 2 < V ∧ P (i + 1) = 9 ∧ (A (i + 1) = (9 - base) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
    (U (i + 1) = 1 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧ carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧ carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧ carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ (Q U L (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧ nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧
    ((U (i + 2) = 9 ∧ P (i + 2) = 9 ∧ (A (i + 2) = base + 9 * carry A (V - (i + 2)) ∧ carry A ((i + 2) + 1) = carry A (V - (i + 2))) ∧ Q U L (i + 2) = 16) ∨
     (base = 5 ∧ U (i + 2) = 13 ∧ P (i + 2) = 3 ∧ A (i + 2) = 9 ∧
       carry A (V - (i + 1)) = 1 ∧ carry A (V - (i + 2)) = 0 ∧
       carry A (V - (i + 3)) = 0 ∧ carry A (i + 3) = 1 ∧
       (U (i + 2) = 13 ∧ T U L (i + 2) = 7 ∧ R U L (i + 2) = 14 ∧ carry U (i + 2) = 0 ∧ carry (T U L) (i + 2) = 0 ∧ carry (R U L) (i + 2) = 0 ∧ carry U (L - ((i + 2) + 1)) = 1 ∧ carry (T U L) (L - ((i + 2) + 1)) = 0 ∧ carry (R U L) (L - ((i + 2) + 1)) = 1 ∧ (Q U L (i + 2) = 9 ∧ carry (Q U L) (i + 2) = 0 ∧ carry (Q U L) (L - (i + 2)) = 1 ∧ nextColumns (Q U L) L (i + 2) = 9 ∧ carry (nextColumns (Q U L) L) (i + 2) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 2) = 0))) ∨
     (base = 5 ∧ U (i + 2) = 14 ∧ P (i + 2) = 4 ∧ (A (i + 2) = 0 + 9 * carry A (V - (i + 2)) ∧ carry A ((i + 2) + 1) = carry A (V - (i + 2))))) := by
  exact same_eleven_one_successor_with_boundary A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hBase hMatch hPi hRun hOne

#print axioms same_eleven_one_successor_with_boundary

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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) :
    30 ≤ V ∧ 32 ≤ L ∧ P 28 = 9 ∧ carry A 29 = carry A (V - 28) ∧
    (U 28 = 1 ∧ T U L 28 = 4 ∧ R U L 28 = 9 ∧ carry U 28 = 1 ∧ carry (T U L) 28 = 1 ∧ carry (R U L) 28 = 0 ∧ carry U (L - (28 + 1)) = 1 ∧ carry (T U L) (L - (28 + 1)) = 0 ∧ carry (R U L) (L - (28 + 1)) = 1 ∧ (Q U L 28 = 9 ∧ carry (Q U L) 28 = 0 ∧ carry (Q U L) (L - 28) = 1 ∧ nextColumns (Q U L) L 28 = 9 ∧ carry (nextColumns (Q U L) L) 28 = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 28 = 0)) ∧
    ((P 25 = 2 ∧ A 28 = 4 + 9 * carry A (V - 28)) ∨
     (P 25 = 11 ∧ A 28 = 6 + 9 * carry A (V - 28))) ∧
    ((U 29 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧ carry A 30 = carry A (V - 29) ∧
       ((P 25 = 2 ∧ A 29 = 5 + 9 * carry A (V - 29)) ∨
        (P 25 = 11 ∧ A 29 = 3 + 9 * carry A (V - 29)))) ∨
     (P 25 = 2 ∧ U 29 = 13 ∧ P 29 = 3 ∧ A 29 = 9 ∧
       carry A (V - 28) = 1 ∧ carry A (V - 29) = 0 ∧ carry A (V - 30) = 0 ∧
       carry A 30 = 1 ∧ (U 29 = 13 ∧ T U L 29 = 7 ∧ R U L 29 = 14 ∧ carry U 29 = 0 ∧ carry (T U L) 29 = 0 ∧ carry (R U L) 29 = 0 ∧ carry U (L - (29 + 1)) = 1 ∧ carry (T U L) (L - (29 + 1)) = 0 ∧ carry (R U L) (L - (29 + 1)) = 1 ∧ (Q U L 29 = 9 ∧ carry (Q U L) 29 = 0 ∧ carry (Q U L) (L - 29) = 1 ∧ nextColumns (Q U L) L 29 = 9 ∧ carry (nextColumns (Q U L) L) 29 = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 29 = 0))) ∨
     (P 25 = 2 ∧ U 29 = 14 ∧ P 29 = 4 ∧ (A 29 = 0 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29)))) := by
  exact same_u26_nine_u28_one_complete_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne

#print axioms same_u26_nine_u28_one_complete_successor
end P196.Research.UniformOneBoundaryAudit
