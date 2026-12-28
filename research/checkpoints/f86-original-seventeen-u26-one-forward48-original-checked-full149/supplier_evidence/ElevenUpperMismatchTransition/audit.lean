import ElevenUpperMismatchTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.ElevenUpperMismatchTransition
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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1)
    (hPi : P i = 11) (hRun : RunFrame U L i) :
    NextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    U (i + 1) ≠ 2 ∧
    UpperPorts (A (i + 1)) (carry A (i + 2)) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) ∧
    carry P (i + 1) = 1 ∧
    (U (i + 1) = 4 → P (i + 1) = 2 ∧ Matched A V (i + 1) 3 ∧ FourFrame U L (i + 1)) ∧
    (U (i + 1) = 9 → P (i + 1) = 7 ∧ Matched A V (i + 1) 8 ∧ RunFrame U L (i + 1)) := same_eleven_upper_mismatch_ports A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hAi hAl hAh hPi hRun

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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1)
    (hPi : P i = 11) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (((U (i + 1)) = 1 ∧ (T U L (i + 1)) = 4 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 2 ∧ (T U L (i + 1)) = 6 ∧ (R U L (i + 1)) = 14 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 3 ∧ (T U L (i + 1)) = 8 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 14 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 3 ∧ (T U L (i + 1)) = 8 ∧ (R U L (i + 1)) = 17 ∧ (Q U L (i + 1)) = 15 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 3 ∧ (T U L (i + 1)) = 8 ∧ (R U L (i + 1)) = 18 ∧ (Q U L (i + 1)) = 16 ∧ (carry U (L - (i + 2))) = 1 ∧ (carry (T U L) (L - (i + 2))) = 1 ∧ (carry (R U L) (L - (i + 2))) = 0) ∨
  ((U (i + 1)) = 4 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1) ∨
  ((U (i + 1)) = 9 ∧ (T U L (i + 1)) = 9 ∧ (R U L (i + 1)) = 9 ∧ (Q U L (i + 1)) = 9 ∧ (carry U (L - (i + 2))) = 0 ∧ (carry (T U L) (L - (i + 2))) = 0 ∧ (carry (R U L) (L - (i + 2))) = 1)) ∧
    U (i + 1) ≠ 2 ∧
    (((U (i + 1)) = 1 → (A (i + 1)) = 9 ∧ (P (i + 1)) = 9 ∧ (carry A (i + 2)) = 0 ∧ (carry A (V - (i + 2))) = 1 ∧ (carry P (W - (i + 1))) = 0 ∧ (carry P (W - (i + 2))) = 0) ∧
  ((U (i + 1)) = 2 → ((A (i + 1)) = 10 ∧ (P (i + 1)) = 0 ∧ (carry P (W - (i + 1))) = 0) ∨
    ((A (i + 1)) = 9 ∧ (P (i + 1)) = 9 ∧ (carry A (V - (i + 2))) = 1 ∧ (carry P (W - (i + 1))) = 1 ∧ (carry P (W - (i + 2))) = 1)) ∧
  ((U (i + 1)) = 3 → (A (i + 1)) = 11 ∧ (P (i + 1)) = 1 ∧ (carry A (i + 2)) = 1 ∧ (carry P (W - (i + 1))) = 0) ∧
  ((U (i + 1)) = 4 → (A (i + 1)) = 12 ∧ (P (i + 1)) = 2 ∧ (carry A (i + 2)) = 1 ∧ (carry P (W - (i + 1))) = 0) ∧
  ((U (i + 1)) = 9 → (A (i + 1)) = 17 ∧ (P (i + 1)) = 7 ∧ (carry A (i + 2)) = 1 ∧ (carry P (W - (i + 1))) = 0)) ∧
    carry P (i + 1) = 1 ∧
    (U (i + 1) = 4 → P (i + 1) = 2 ∧ (A (i + 1) = 3 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ (U (i + 1) = 4 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) ∧
    (U (i + 1) = 9 → P (i + 1) = 7 ∧ (A (i + 1) = 8 + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ (U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) := same_eleven_upper_mismatch_ports A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hAi hAl hAh hPi hRun

#print axioms same_eleven_upper_mismatch_ports

