import TwelveStateExitRestriction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.TwelveStateExitRestriction
set_option autoImplicit false
set_option Elab.async false

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : StateFrame U L i 12 4 9 0 0 0 0 1 1) :
    TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := same_twelve_state_next_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun

example
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : (U i = 12 ∧ T U L i = 4 ∧ R U L i = 9 ∧
  carry U i = 0 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 6 ∧ (T U L (i + 1)) = 14 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 8 ∧ (T U L (i + 1)) = 17 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 8 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 8 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 9 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
    (Q U L (i + 1) = 9 → ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) := same_twelve_state_next_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun

#print axioms same_twelve_state_next_rows

example
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2) (hMatch : Matched A V i 3) (hU8 : U (i + 1) = 8) :
    P (i + 1) = 6 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0 ∧
    Matched A V (i + 1) 3 := same_two_base_three_eight_port A P U V W i hA hP hWV hi hGrowA hGrowP hAP hPU hPi hMatch hU8

example
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2) (hMatch : (A i = 3 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) (hU8 : U (i + 1) = 8) :
    P (i + 1) = 6 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0 ∧
    (A (i + 1) = 3 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) := same_two_base_three_eight_port A P U V W i hA hP hWV hi hGrowA hGrowP hAP hPU hPi hMatch hU8

#print axioms same_two_base_three_eight_port

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hPi : P i = 6) (hUi : U i = 8) (hTi : T U L i = 18)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1) :
    carry (R U L) (L - (i + 1)) = 0 := same_six_tail_reflected_zero P U W L i hP hU hT hR hLW hi hGrowP hPU hU0 hT0 hPi hUi hTi hUl hTl hUh hTh

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hPi : P i = 6) (hUi : U i = 8) (hTi : T U L i = 18)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1) :
    carry (R U L) (L - (i + 1)) = 0 := same_six_tail_reflected_zero P U W L i hP hU hT hR hLW hi hGrowP hPU hU0 hT0 hPi hUi hTi hUl hTl hUh hTh

#print axioms same_six_tail_reflected_zero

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 2) (hMatch : Matched A V i 3)
    (hRun : StateFrame U L i 12 4 9 0 0 0 0 1 1) :
    TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    Q U L (i + 1) ≠ 15 ∧ Q U L (i + 1) ≠ 16 ∧
    (Q U L (i + 1) ≠ 9 → Q U L (i + 1) = 14 ∧ U (i + 1) = 8 ∧
      P (i + 1) = 6 ∧ Matched A V (i + 1) 3 ∧
      carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0) := same_twelve_matched_excludes_fifteen A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hRun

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 2) (hMatch : (A i = 3 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hRun : (U i = 12 ∧ T U L i = 4 ∧ R U L i = 9 ∧
  carry U i = 0 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 6 ∧ (T U L (i + 1)) = 14 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 8 ∧ (T U L (i + 1)) = 17 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 8 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 8 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 9 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
    Q U L (i + 1) ≠ 15 ∧ Q U L (i + 1) ≠ 16 ∧
    (Q U L (i + 1) ≠ 9 → Q U L (i + 1) = 14 ∧ U (i + 1) = 8 ∧
      P (i + 1) = 6 ∧ (A (i + 1) = 3 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
      carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0) := same_twelve_matched_excludes_fifteen A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hRun

#print axioms same_twelve_matched_excludes_fifteen

