import LowerMismatchBaseSixReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.LowerMismatchBaseSixReturn
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hPi : P i = 16) (hRun : RunFrame U L i) (hMatch : Matched A V i 6) :
    RunFrame U L (i + 1) ∧ P (i + 1) = 11 ∧ carry P (i + 1) = 1 ∧
    Matched A V (i + 1) 5 := same_sixteen_base_six_returns_eleven A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun hMatch

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hPi : P i = 16) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) (hMatch : (A i = 6 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) :
    (U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ P (i + 1) = 11 ∧ carry P (i + 1) = 1 ∧
    (A (i + 1) = 5 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) := same_sixteen_base_six_returns_eleven A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun hMatch

#print axioms same_sixteen_base_six_returns_eleven

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 1)
    (hAh : carry A (V - (i + 1)) = 0)
    (hPi : P i = 2) (hRun : RunFrame U L i) (hNextNine : U (i + 1) = 9) :
    RunFrame U L (i + 2) ∧ P (i + 2) = 11 ∧ carry P (i + 2) = 1 ∧
    Matched A V (i + 2) 5 := same_lower_mismatch_nine_returns_eleven_in_two A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hAi hAl hAh hPi hRun hNextNine

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 1)
    (hAh : carry A (V - (i + 1)) = 0)
    (hPi : P i = 2) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) (hNextNine : U (i + 1) = 9) :
    (U (i + 2) = 9 ∧ T U L (i + 2) = 9 ∧ R U L (i + 2) = 9 ∧
  carry U (i + 2) = 1 ∧ carry (T U L) (i + 2) = 1 ∧ carry (R U L) (i + 2) = 0 ∧
  carry U (L - ((i + 2) + 1)) = 0 ∧ carry (T U L) (L - ((i + 2) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 2) + 1)) = 1 ∧ ((Q U L) (i + 2) = 9 ∧ carry (Q U L) (i + 2) = 0 ∧ carry (Q U L) (L - (i + 2)) = 1 ∧
  nextColumns (Q U L) L (i + 2) = 9 ∧ carry (nextColumns (Q U L) L) (i + 2) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 2) = 0)) ∧ P (i + 2) = 11 ∧ carry P (i + 2) = 1 ∧
    (A (i + 2) = 5 + 9 * carry A (V - (i + 2)) ∧
  carry A ((i + 2) + 1) = carry A (V - (i + 2))) := same_lower_mismatch_nine_returns_eleven_in_two A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hAi hAl hAh hPi hRun hNextNine

#print axioms same_lower_mismatch_nine_returns_eleven_in_two

