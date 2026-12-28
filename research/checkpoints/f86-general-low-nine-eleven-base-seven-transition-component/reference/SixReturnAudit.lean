import SixNineZeroReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.TwelveStateExitRestriction P196.Research.TwelveSixPortExclusion P196.Research.TwelveThreeRowSupport P196.Research.LowNineSevenTransition P196.Research.SixNineZeroReturn
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hMatch : Matched A V i 8)
    (hState : StateFrame U L i 18 16 14 0 1 0 0 1 1) : False := same_matched_eight_cannot_have_state_eighteen A P U V W L i hA hP hU hT hR hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hA0 hPi hMatch hState

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hMatch : (A i = 8 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hState : (U i = 18 ∧ T U L i = 16 ∧ R U L i = 14 ∧
  carry U i = 0 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) : False := same_matched_eight_cannot_have_state_eighteen A P U V W L i hA hP hU hT hR hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hA0 hPi hMatch hState

#print axioms same_matched_eight_cannot_have_state_eighteen

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hMatch : Matched A V i 7)
    (hState : StateFrame U L i 17 14 9 0 1 0 0 0 1) :
    RunFrame U L (i + 1) ∧ P (i + 1) = 11 ∧
    carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 4 := same_seventeen_seven_match_returns_run A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hState

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hMatch : (A i = 7 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hState : (U i = 17 ∧ T U L i = 14 ∧ R U L i = 9 ∧
  carry U i = 0 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ P (i + 1) = 11 ∧
    carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧ (A (i + 1) = 4 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) := same_seventeen_seven_match_returns_run A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hState

#print axioms same_seventeen_seven_match_returns_run

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 9) (hPl : carry P i = 1)
    (hPh : carry P (W - (i + 1)) = 0) (hMatch : Matched A V i 0)
    (hState : StateFrame U L i 6 14 9 1 0 0 1 1 1) :
    StateFrame U L (i + 1) 17 14 9 0 1 0 0 0 1 ∧
    P (i + 1) = 7 ∧ carry P (i + 1) = 1 ∧ Matched A V (i + 1) 7 ∧
    RunFrame U L (i + 2) ∧ P (i + 2) = 11 ∧
    carry P (i + 2) = 0 ∧ carry P (W - (i + 2)) = 1 ∧ Matched A V (i + 2) 4 := same_six_nine_zero_match_returns_run A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hPh hMatch hState

example
    (A P U : Nat → Nat) (V W L i : Nat)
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 9) (hPl : carry P i = 1)
    (hPh : carry P (W - (i + 1)) = 0) (hMatch : (A i = 0 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hState : (U i = 6 ∧ T U L i = 14 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (U (i + 1) = 17 ∧ T U L (i + 1) = 14 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧
    P (i + 1) = 7 ∧ carry P (i + 1) = 1 ∧ (A (i + 1) = 7 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
    (U (i + 2) = 9 ∧ T U L (i + 2) = 9 ∧ R U L (i + 2) = 9 ∧
  carry U (i + 2) = 1 ∧ carry (T U L) (i + 2) = 1 ∧ carry (R U L) (i + 2) = 0 ∧
  carry U (L - ((i + 2) + 1)) = 0 ∧ carry (T U L) (L - ((i + 2) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 2) + 1)) = 1 ∧ ((Q U L) (i + 2) = 9 ∧ carry (Q U L) (i + 2) = 0 ∧ carry (Q U L) (L - (i + 2)) = 1 ∧
  nextColumns (Q U L) L (i + 2) = 9 ∧ carry (nextColumns (Q U L) L) (i + 2) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 2) = 0)) ∧ P (i + 2) = 11 ∧
    carry P (i + 2) = 0 ∧ carry P (W - (i + 2)) = 1 ∧ (A (i + 2) = 4 + 9 * carry A (V - (i + 2)) ∧
  carry A ((i + 2) + 1) = carry A (V - (i + 2))) := same_six_nine_zero_match_returns_run A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hPh hMatch hState

#print axioms same_six_nine_zero_match_returns_run

