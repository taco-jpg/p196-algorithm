import PostThirteenReentry
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.ThirteenStateSuccessor P196.Research.PostThirteenReentry
set_option autoImplicit false
set_option Elab.async false

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 9) (hPl : carry P i = 0) (hPh : carry P (W - i) = 1)
    (hRun : StateFrame U L i 13 7 14 1 0 1 0 0 0) :
    PostThirteenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    P (i + 1) = U (i + 1) + 10 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := same_post_thirteen_next_rows P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hPl hPh hRun

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 9) (hPl : carry P i = 0) (hPh : carry P (W - i) = 1)
    (hRun : (U i = 13 ∧ T U L i = 7 ∧ R U L i = 14 ∧
  carry U i = 1 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 1 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 0 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (((U (i + 1)) = 0 ∧ (T U L (i + 1)) = 2 ∧ (R U L (i + 1)) = 4 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 1 ∧ (T U L (i + 1)) = 3 ∧ (R U L (i + 1)) = 6 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 1 ∧ (T U L (i + 1)) = 3 ∧ (R U L (i + 1)) = 7 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 1 ∧ (T U L (i + 1)) = 3 ∧ (R U L (i + 1)) = 7 ∧ (Q U L (i + 1)) = 16 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 1 ∧ (T U L (i + 1)) = 4 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0)) ∧
    P (i + 1) = U (i + 1) + 10 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Q U L (i + 1) = 9 → ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) := same_post_thirteen_next_rows P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hPl hPh hRun

#print axioms same_post_thirteen_next_rows

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 10) (hRun : StateFrame U L i 0 2 4 1 0 1 1 0 0) : False := same_zero_state_impossible P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 10) (hRun : (U i = 0 ∧ T U L i = 2 ∧ R U L i = 4 ∧
  carry U i = 1 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 1 ∧
  carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 0 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) : False := same_zero_state_impossible P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun

#print axioms same_zero_state_impossible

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
    (hPi : P i = 9) (hPl : carry P i = 0) (hPh : carry P (W - i) = 1)
    (hRun : StateFrame U L i 13 7 14 1 0 1 0 0 0)
    (hQnext : Q U L (i + 1) = 9) :
    StateFrame U L (i + 1) 1 4 9 1 0 1 1 1 0 ∧
    P (i + 1) = 11 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Matched A V i 5 → Matched A V (i + 1) 6) ∧
    (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - (i + 1)) = 0 →
      Matched A V (i + 1) 1) := same_post_thirteen_nine_reentry A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hPl hPh hRun hQnext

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
    (hPi : P i = 9) (hPl : carry P i = 0) (hPh : carry P (W - i) = 1)
    (hRun : (U i = 13 ∧ T U L i = 7 ∧ R U L i = 14 ∧
  carry U i = 1 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 1 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 0 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)))
    (hQnext : Q U L (i + 1) = 9) :
    (U (i + 1) = 1 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 1 ∧
  carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 1 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 0 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧
    P (i + 1) = 11 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    ((A i = 5 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)) → (A (i + 1) = 6 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1)))) ∧
    (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - (i + 1)) = 0 →
      (A (i + 1) = 1 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1)))) := same_post_thirteen_nine_reentry A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hPl hPh hRun hQnext

#print axioms same_post_thirteen_nine_reentry

