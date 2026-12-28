import ZeroNineSeventeenExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.TwelveStateExitRestriction P196.Research.TwelveSixPortExclusion P196.Research.TwelveThreeRowSupport P196.Research.LowNineSevenTransition P196.Research.SeventeenNineBaseBound P196.Research.ActualAncestorPhaseClosure P196.Research.ZeroNineSeventeenExit
set_option autoImplicit false
set_option Elab.async false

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hBase : base ≤ 9)
    (hMatch : Matched A V i base) (hRun : StateFrame U L i 9 9 9 0 0 0 1 1 1) :
    U (i + 1) = 17 →
    base ≤ 3 ∧ P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    Matched A V (i + 1) (9 - base) ∧ StateFrame U L (i + 1) 17 14 9 0 0 0 0 1 1 ∧
    SeventeenNextRows (U (i + 2)) (T U L (i + 2)) (R U L (i + 2)) (Q U L (i + 2))
      (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) (carry (R U L) (L - (i + 3))) ∧
    P (i + 2) = U (i + 2) + 10 ∧ carry P (i + 2) = 0 ∧
    (Q U L (i + 2) ≠ 9 →
      base ≤ 1 ∧ U (i + 2) = 8 ∧ P (i + 2) = 18 ∧
      ((base = 0 ∧ Matched A V (i + 2) 9) ∨
       (base = 1 ∧ UpperMismatch A V (i + 2)))) := same_zero_low_nine_seventeen_exit_ports A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hBase hMatch hRun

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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hBase : base ≤ 9)
    (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 0 ∧ carry (T U L) i = 0 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 1 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    U (i + 1) = 17 →
    base ≤ 3 ∧ P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (A (i + 1) = (9 - base) + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ (U (i + 1) = 17 ∧ T U L (i + 1) = 14 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 1 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧
    (((U (i + 2)) = 6 ∧ (T U L (i + 2)) = 14 ∧ (R U L (i + 2)) = 9 ∧ (Q U L (i + 2)) = 9 ∧ (carry U (L - (i + 3))) = 1 ∧ (carry (T U L) (L - (i + 3))) = 0 ∧ (carry (R U L) (L - (i + 3))) = 1) ∨
  ((U (i + 2)) = 7 ∧ (T U L (i + 2)) = 16 ∧ (R U L (i + 2)) = 14 ∧ (Q U L (i + 2)) = 9 ∧ (carry U (L - (i + 3))) = 1 ∧ (carry (T U L) (L - (i + 3))) = 1 ∧ (carry (R U L) (L - (i + 3))) = 1) ∨
  ((U (i + 2)) = 8 ∧ (T U L (i + 2)) = 18 ∧ (R U L (i + 2)) = 17 ∧ (Q U L (i + 2)) = 14 ∧ (carry U (L - (i + 3))) = 1 ∧ (carry (T U L) (L - (i + 3))) = 0 ∧ (carry (R U L) (L - (i + 3))) = 0) ∨
  ((U (i + 2)) = 8 ∧ (T U L (i + 2)) = 18 ∧ (R U L (i + 2)) = 17 ∧ (Q U L (i + 2)) = 15 ∧ (carry U (L - (i + 3))) = 1 ∧ (carry (T U L) (L - (i + 3))) = 0 ∧ (carry (R U L) (L - (i + 3))) = 1) ∨
  ((U (i + 2)) = 8 ∧ (T U L (i + 2)) = 18 ∧ (R U L (i + 2)) = 18 ∧ (Q U L (i + 2)) = 16 ∧ (carry U (L - (i + 3))) = 1 ∧ (carry (T U L) (L - (i + 3))) = 1 ∧ (carry (R U L) (L - (i + 3))) = 0)) ∧
    P (i + 2) = U (i + 2) + 10 ∧ carry P (i + 2) = 0 ∧
    (Q U L (i + 2) ≠ 9 →
      base ≤ 1 ∧ U (i + 2) = 8 ∧ P (i + 2) = 18 ∧
      ((base = 0 ∧ (A (i + 2) = 9 + 9 * carry A (V - (i + 2)) ∧
  carry A ((i + 2) + 1) = carry A (V - (i + 2)))) ∨
       (base = 1 ∧ (A (i + 2) = 9 ∧ carry A ((i + 2) + 1) = 0 ∧ carry A (V - (i + 2)) = 1)))) := same_zero_low_nine_seventeen_exit_ports A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hBase hMatch hRun

#print axioms same_zero_low_nine_seventeen_exit_ports

