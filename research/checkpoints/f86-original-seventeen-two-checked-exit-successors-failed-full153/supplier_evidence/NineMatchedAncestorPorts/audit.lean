import NineMatchedAncestorPorts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (base a alpha beta delta p : Nat)
    (hBase : base ≤ 8) (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (base + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10) :
    CarryTransfer base a ((a + alpha) / 10) alpha beta delta p := matched_ancestor_transfer_scalar base a alpha beta delta p hBase hA hAlpha hDelta hCurrent hBack hP

example (base a alpha beta delta p : Nat)
    (hBase : base ≤ 8) (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (base + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10) :
    ((a + base = p + 9 * beta ∧ ((a + alpha) / 10) = beta) ∨
  (a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ ((a + alpha) / 10) = 1 ∧ p + 1 = base) ∨
  (a = 9 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 ∧ ((a + alpha) / 10) = 0 ∧ p = base + 10)) := matched_ancestor_transfer_scalar base a alpha beta delta p hBase hA hAlpha hDelta hCurrent hBack hP

#print axioms matched_ancestor_transfer_scalar

example
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 8) (hMatch : Matched A V i base) :
    CarryTransfer base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP hBase hMatch

example
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 8) (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) :
    (((A (i + 1)) + base = (P (i + 1)) + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1)))) ∨
  ((A (i + 1)) = 9 ∧ (carry A (V - i)) = 1 ∧ (carry A (V - (i + 1))) = 0 ∧ (carry A (V - (i + 2))) = 0 ∧ (carry A (i + 2)) = 1 ∧ (P (i + 1)) + 1 = base) ∨
  ((A (i + 1)) = 9 ∧ (carry A (V - i)) = 0 ∧ (carry A (V - (i + 1))) = 1 ∧ (carry A (V - (i + 2))) = 1 ∧ (carry A (i + 2)) = 0 ∧ (P (i + 1)) = base + 10)) := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP hBase hMatch

#print axioms same_matched_ancestor_transfer

example
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base ≤ 2) (hMatch : Matched A V i base) (hPi : P i = 2) :
    TwoPorts base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (U (i + 1)) ∧
      carry P (i + 1) = 0 := same_two_phase_ancestor_ports A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hBase hMatch hPi

example
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base ≤ 2) (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) (hPi : P i = 2) :
    ((((A (i + 1)) + base = (P (i + 1)) + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1)))) ∨
  ((A (i + 1)) = 9 ∧ (carry A (V - i)) = 1 ∧ (carry A (V - (i + 1))) = 0 ∧ (carry A (V - (i + 2))) = 0 ∧ (carry A (i + 2)) = 1 ∧ (P (i + 1)) + 1 = base) ∨
  ((A (i + 1)) = 9 ∧ (carry A (V - i)) = 0 ∧ (carry A (V - (i + 1))) = 1 ∧ (carry A (V - (i + 2))) = 1 ∧ (carry A (i + 2)) = 0 ∧ (P (i + 1)) = base + 10)) ∧ 2 ≤ (U (i + 1)) ∧
  ((U (i + 1)) = 2 → (P (i + 1)) = 0 ∧ (carry P (W - (i + 1))) = 0) ∧
  ((U (i + 1)) = 3 → ((P (i + 1)) = 1 ∧ (carry P (W - (i + 1))) = 0) ∨ ((P (i + 1)) = 10 ∧ (carry P (W - (i + 1))) = 1)) ∧
  ((U (i + 1)) = 4 → ((P (i + 1)) = 2 ∧ (carry P (W - (i + 1))) = 0) ∨ ((P (i + 1)) = 11 ∧ (carry P (W - (i + 1))) = 1)) ∧
  ((U (i + 1)) = 9 → (P (i + 1)) = 7 ∧ (A (i + 1)) = (7 - base) + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1))) ∧ (carry P (W - (i + 1))) = 0)) ∧
      carry P (i + 1) = 0 := same_two_phase_ancestor_ports A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hBase hMatch hPi

#print axioms same_two_phase_ancestor_ports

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
    (hBase : base ≤ 8) (hMatch : Matched A V i base)
    (hPi : P i = 7) (hRun : RunFrame U L i) :
    RunFrame U L (i + 1) ∧ carry P (i + 1) = 0 ∧
      SevenPorts base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
        (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) := same_seven_phase_ancestor_ports A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hBase hMatch hPi hRun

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
    (hBase : base ≤ 8) (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)))
    (hPi : P i = 7) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ carry P (i + 1) = 0 ∧
      (((P (i + 1)) = 2 ∧ base ≤ 2 ∧ (A (i + 1)) = (2 - base) + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1)))) ∨
  ((P (i + 1)) = 11 ∧ 2 ≤ base ∧ (A (i + 1)) = (11 - base) + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1)))) ∨
  ((P (i + 1)) = 2 ∧ base = 3 ∧ (A (i + 1)) = 9 ∧ (carry A (V - i)) = 1 ∧ (carry A (V - (i + 1))) = 0 ∧ (carry A (V - (i + 2))) = 0 ∧ (carry A (i + 2)) = 1) ∨
  ((P (i + 1)) = 11 ∧ base = 1 ∧ (A (i + 1)) = 9 ∧ (carry A (V - i)) = 0 ∧ (carry A (V - (i + 1))) = 1 ∧ (carry A (V - (i + 2))) = 1 ∧ (carry A (i + 2)) = 0)) := same_seven_phase_ancestor_ports A P U V W L i base hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hBase hMatch hPi hRun

#print axioms same_seven_phase_ancestor_ports

