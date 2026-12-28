import UniformNinePhaseTransitions
namespace P196.Research.UniformNinePhaseTransitionsAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.UniformNinePhaseTransitions
set_option autoImplicit false
set_option Elab.async false

example (a base alpha beta delta p k n : Nat)
    (ha : a ≤ 18) (hBase : base ≤ 9) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hp : p ≤ 18) (hn : n ≤ 1)
    (hCurrent : alpha = (base + 9 * alpha + beta) / 10)
    (hBeta : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10)
    (hk : k = (p + n) / 10) (he : 9 = (p + 1) % 10 + 1 + k) :
    ((p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1)) ∧
    (((a + alpha) / 10 = beta ∧ a + base = p + 9 * beta) ∨
     (base = 8 ∧ a = 9 ∧ p = 7 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ (a + alpha) / 10 = 1) ∨
     (base = 6 ∧ a = 9 ∧ p = 16 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 ∧ (a + alpha) / 10 = 0)) := by
  exact general_eleven_nine_port_scalar a base alpha beta delta p k n ha hBase hAlpha hDelta hp hn hCurrent hBeta hP hk he

#print axioms general_eleven_nine_port_scalar

example
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base ≤ 9)
    (hAi : A i = base + 9 * carry A (V - i))
    (hAlow : carry A (i + 1) = carry A (V - i)) (hPi : P i = 11) (hUnext : U (i + 1) = 9) :
    ((P (i + 1) = 7 ∧ carry P (W - (i + 1)) = 0) ∨
     (P (i + 1) = 16 ∧ carry P (W - (i + 1)) = 1)) ∧
    ((carry A (i + 2) = carry A (V - (i + 1)) ∧
       A (i + 1) + base = P (i + 1) + 9 * carry A (V - (i + 1))) ∨
     (base = 8 ∧ A (i + 1) = 9 ∧ P (i + 1) = 7 ∧ carry A (V - i) = 1 ∧
       carry A (V - (i + 1)) = 0 ∧ carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1) ∨
     (base = 6 ∧ A (i + 1) = 9 ∧ P (i + 1) = 16 ∧ carry A (V - i) = 0 ∧
       carry A (V - (i + 1)) = 1 ∧ carry A (V - (i + 2)) = 1 ∧ carry A (i + 2) = 0)) := by
  exact same_eleven_nine_ancestor_port A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hBase hAi hAlow hPi hUnext

#print axioms same_eleven_nine_ancestor_port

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
    (hPi : P i = 16) (hRun : (U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ (Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    (U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧ carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧ carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧ carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ (Q U L (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧ nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∧ (P (i + 1) = 2 ∨ P (i + 1) = 11) ∧
      carry P (i + 1) = 1 := by
  exact same_sixteen_predecessor_preserves_run_frame P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun

#print axioms same_sixteen_predecessor_preserves_run_frame
end P196.Research.UniformNinePhaseTransitionsAudit
