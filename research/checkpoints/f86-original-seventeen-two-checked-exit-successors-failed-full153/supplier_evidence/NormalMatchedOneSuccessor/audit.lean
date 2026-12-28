import NormalMatchedOneSuccessor
namespace P196.Research.NormalMatchedOneSuccessorAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NormalMatchedOneSuccessor
set_option autoImplicit false
set_option Elab.async false

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : (U i = 1 ∧ T U L i = 4 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ (Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    ((U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 18 ∧ Q U L (i + 1) = 16 ∧ carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0) ∨
      (U (i + 1) = 12 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧ Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
      (U (i + 1) = 13 ∧ T U L (i + 1) = 7 ∧ R U L (i + 1) = 14 ∧ Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
      (U (i + 1) = 14 ∧ T U L (i + 1) = 8 ∧ R U L (i + 1) = 17 ∧ Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 0) ∨
      (U (i + 1) = 14 ∧ T U L (i + 1) = 8 ∧ R U L (i + 1) = 17 ∧ Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
      (U (i + 1) = 14 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 18 ∧ Q U L (i + 1) = 16 ∧ carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0)) ∧ carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 0 ∧ (Q U L (i + 1) = 9 → (Q U L (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧ nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) := by
  exact same_one_frame_next_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun

#print axioms same_one_frame_next_rows

example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hBase : base = 4 ∨ base = 6) (hMatch : (A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)))
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hRun : (U i = 1 ∧ T U L i = 4 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ (Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    ((U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 18 ∧ Q U L (i + 1) = 16 ∧ carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0) ∨
      (U (i + 1) = 12 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧ Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
      (U (i + 1) = 13 ∧ T U L (i + 1) = 7 ∧ R U L (i + 1) = 14 ∧ Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
      (U (i + 1) = 14 ∧ T U L (i + 1) = 8 ∧ R U L (i + 1) = 17 ∧ Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 0) ∨
      (U (i + 1) = 14 ∧ T U L (i + 1) = 8 ∧ R U L (i + 1) = 17 ∧ Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1) ∨
      (U (i + 1) = 14 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 18 ∧ Q U L (i + 1) = 16 ∧ carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0)) ∧
    ((U (i + 1) = 9 ∧ P (i + 1) = 9 ∧ (A (i + 1) = (9 - base) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1)))) ∨
     (base = 4 ∧ U (i + 1) = 13 ∧ P (i + 1) = 3 ∧ A (i + 1) = 9 ∧
       carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
       carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
       (U (i + 1) = 13 ∧ T U L (i + 1) = 7 ∧ R U L (i + 1) = 14 ∧ carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧ carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧ carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ (Q U L (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧ nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) ∨
     (base = 4 ∧ U (i + 1) = 14 ∧ P (i + 1) = 4 ∧ (A (i + 1) = 0 + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1))))) := by
  exact same_matched_one_successor A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hBase hMatch hPi hPl hPh hRun

#print axioms same_matched_one_successor

example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 2 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hBase : base = 3 ∨ base = 5) (hMatch : (A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)))
    (hPi : P i = 11) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ (Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) (hOne : U (i + 1) = 1) :
    P (i + 1) = 9 ∧ (A (i + 1) = (9 - base) + 9 * carry A (V - (i + 1)) ∧ carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
    (U (i + 1) = 1 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧ carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧ carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧ carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ (Q U L (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧ nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧
    ((U (i + 2) = 9 ∧ P (i + 2) = 9 ∧ (A (i + 2) = base + 9 * carry A (V - (i + 2)) ∧ carry A ((i + 2) + 1) = carry A (V - (i + 2))) ∧ Q U L (i + 2) = 16) ∨
     (base = 5 ∧ U (i + 2) = 13 ∧ P (i + 2) = 3 ∧ A (i + 2) = 9 ∧
       carry A (V - (i + 1)) = 1 ∧ carry A (V - (i + 2)) = 0 ∧
       carry A (V - (i + 3)) = 0 ∧ carry A (i + 3) = 1 ∧
       (U (i + 2) = 13 ∧ T U L (i + 2) = 7 ∧ R U L (i + 2) = 14 ∧ carry U (i + 2) = 0 ∧ carry (T U L) (i + 2) = 0 ∧ carry (R U L) (i + 2) = 0 ∧ carry U (L - ((i + 2) + 1)) = 1 ∧ carry (T U L) (L - ((i + 2) + 1)) = 0 ∧ carry (R U L) (L - ((i + 2) + 1)) = 1 ∧ (Q U L (i + 2) = 9 ∧ carry (Q U L) (i + 2) = 0 ∧ carry (Q U L) (L - (i + 2)) = 1 ∧ nextColumns (Q U L) L (i + 2) = 9 ∧ carry (nextColumns (Q U L) L) (i + 2) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 2) = 0))) ∨
     (base = 5 ∧ U (i + 2) = 14 ∧ P (i + 2) = 4 ∧ (A (i + 2) = 0 + 9 * carry A (V - (i + 2)) ∧ carry A ((i + 2) + 1) = carry A (V - (i + 2))))) := by
  exact same_eleven_one_successor A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hBase hMatch hPi hRun hOne

#print axioms same_eleven_one_successor
end P196.Research.NormalMatchedOneSuccessorAudit
