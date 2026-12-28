import SeventeenEightMatchedTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.TwelveStateExitRestriction P196.Research.TwelveSixPortExclusion P196.Research.TwelveThreeRowSupport P196.Research.LowNineSevenTransition P196.Research.LowNineElevenSevenTransition P196.Research.SeventeenEightMatchedTransition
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
    (ulNext : carry U (i + 1) = 1)
    (tlNext : carry (T U L) (i + 1) = 1)
    (rlNext : carry (R U L) (i + 1) = 1)
    (uhNext : carry U (L - (i + 1)) = 1)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    SeventeenEightNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := same_next_carries_111_reflected_111_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uhNext thNext rhNext qFrame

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
    (ulNext : carry U (i + 1) = 1)
    (tlNext : carry (T U L) (i + 1) = 1)
    (rlNext : carry (R U L) (i + 1) = 1)
    (uhNext : carry U (L - (i + 1)) = 1)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)) :
    (((U (i + 1)) = 17 ∧ (T U L (i + 1)) = 16 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 17 ∧ (R U L (i + 1)) = 16 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 16 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
    (Q U L (i + 1) = 9 → ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) := same_next_carries_111_reflected_111_rows U L i hU hT hR hQ hB hi hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uhNext thNext rhNext qFrame

#print axioms same_next_carries_111_reflected_111_rows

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hPl : carry P i = 0)
    (hMatch : Matched A V i 6)
    (hRun : StateFrame U L i 17 16 14 1 1 0 1 1 1) :
    (SeventeenEightNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ Matched A V (i + 1) 3 ∧
    Q U L (i + 1) ≠ 16 ∧
    ((StateFrame U L (i + 1) 17 16 14 1 1 1 1 1 0 ∧ carry P (W - (i + 1)) = 0) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 17 ∧ R U L (i + 1) = 16 ∧
      Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 17 ∧
      Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9)) := same_seventeen_eight_matched_six_transition A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hMatch hRun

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hPl : carry P i = 0)
    (hMatch : (A i = 6 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hRun : (U i = 17 ∧ T U L i = 16 ∧ R U L i = 14 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    ((((U (i + 1)) = 17 ∧ (T U L (i + 1)) = 16 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 17 ∧ (R U L (i + 1)) = 16 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 16 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
     (Q U L (i + 1) = 9 → ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ (A (i + 1) = 3 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
    Q U L (i + 1) ≠ 16 ∧
    (((U (i + 1) = 17 ∧ T U L (i + 1) = 16 ∧ R U L (i + 1) = 14 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
  carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 1 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 0 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ carry P (W - (i + 1)) = 0) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 17 ∧ R U L (i + 1) = 16 ∧
      Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 17 ∧
      Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9)) := same_seventeen_eight_matched_six_transition A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hMatch hRun

#print axioms same_seventeen_eight_matched_six_transition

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hPl : carry P i = 0)
    (hMatch : Matched A V i 6)
    (hRun : StateFrame U L i 17 16 14 1 1 0 1 1 1) :
    ((SeventeenEightNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ Matched A V (i + 1) 3 ∧
    Q U L (i + 1) ≠ 16 ∧
    ((StateFrame U L (i + 1) 17 16 14 1 1 1 1 1 0 ∧ carry P (W - (i + 1)) = 0) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 17 ∧ R U L (i + 1) = 16 ∧
      Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 17 ∧
      Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9))) ∧ Q U L (i + 1) ≠ 14 := same_seventeen_eight_matched_six_excludes_fourteen A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hMatch hRun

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hPl : carry P i = 0)
    (hMatch : (A i = 6 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hRun : (U i = 17 ∧ T U L i = 16 ∧ R U L i = 14 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (((((U (i + 1)) = 17 ∧ (T U L (i + 1)) = 16 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 17 ∧ (R U L (i + 1)) = 16 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 18 ∧ (T U L (i + 1)) = 18 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 16 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
     (Q U L (i + 1) = 9 → ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ (A (i + 1) = 3 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧
    Q U L (i + 1) ≠ 16 ∧
    (((U (i + 1) = 17 ∧ T U L (i + 1) = 16 ∧ R U L (i + 1) = 14 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
  carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 1 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 0 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ carry P (W - (i + 1)) = 0) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 17 ∧ R U L (i + 1) = 16 ∧
      Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 17 ∧
      Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9))) ∧ Q U L (i + 1) ≠ 14 := same_seventeen_eight_matched_six_excludes_fourteen A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hMatch hRun

#print axioms same_seventeen_eight_matched_six_excludes_fourteen

