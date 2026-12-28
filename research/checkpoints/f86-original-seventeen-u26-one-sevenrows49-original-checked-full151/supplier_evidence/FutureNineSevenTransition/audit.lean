import FutureNineSevenTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
set_option autoImplicit false
set_option Elab.async false

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 7) (hRun : RunFrame U L i) :
    RunFrame U L (i + 1) ∧ (P (i + 1) = 2 ∨ P (i + 1) = 11) ∧
      carry P (i + 1) = 0 := same_seven_predecessor_preserves_run_frame P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun

#print axioms same_seven_predecessor_preserves_run_frame

-- Complete expanded actual-witness RunFrame literal audit.
example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 7) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ (Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧ carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧ carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧ carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ (Q U L (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧ nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ (P (i + 1) = 2 ∨ P (i + 1) = 11) ∧
      carry P (i + 1) = 0 := same_seven_predecessor_preserves_run_frame P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
