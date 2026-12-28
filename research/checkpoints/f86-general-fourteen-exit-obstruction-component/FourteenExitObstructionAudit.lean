import FourteenExitObstruction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit P196.Research.FourteenExitObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hb : 2 ≤ base) (hBase : base ≤ 8)
    (hMatch : Matched A V i base) (hPi : P i = 2) : 3 ≤ U (i + 1) := same_matched_two_predecessor_three_lower A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hb hBase hMatch hPi

example
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hb : 2 ≤ base) (hBase : base ≤ 8)
    (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) (hPi : P i = 2) : 3 ≤ U (i + 1) := same_matched_two_predecessor_three_lower A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hb hBase hMatch hPi

#print axioms same_matched_two_predecessor_three_lower

example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hb : 2 ≤ base) (hBase : base ≤ 8)
    (hMatch : Matched A V i base) (hPi : P i = 2)
    (hRow : LowFourExitRow U L i) : False := same_matched_two_low_four_exit_impossible A P U V W L i base hA hP hU hT hR hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hb hBase hMatch hPi hRow

example
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hb : 2 ≤ base) (hBase : base ≤ 8)
    (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) (hPi : P i = 2)
    (hRow : (U i = 4 ∧ T U L i = 8 ∧ carry U i = 0 ∧ carry (T U L) i = 1 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 0)) : False := same_matched_two_low_four_exit_impossible A P U V W L i base hA hP hU hT hR hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hb hBase hMatch hPi hRow

#print axioms same_matched_two_low_four_exit_impossible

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
    (hMatch : Matched A V i 0) (hPi : P i = 2) (hRun : FourFrame U L i) :
    Q U L (i + 1) ≠ 14 := same_matched_zero_two_four_frame_excludes_fourteen A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hMatch hPi hRun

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
    (hMatch : (A i = 0 + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) (hPi : P i = 2) (hRun : (U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    Q U L (i + 1) ≠ 14 := same_matched_zero_two_four_frame_excludes_fourteen A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hMatch hPi hRun

#print axioms same_matched_zero_two_four_frame_excludes_fourteen

