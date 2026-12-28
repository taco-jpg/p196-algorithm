import NinePhaseElevenPorts
namespace P196.Research.NinePhaseElevenPortsAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NinePhaseElevenPorts
set_option autoImplicit false
set_option Elab.async false
theorem literal_1 (base a alpha beta delta p k n u : Nat)
    (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1) (hN : n ≤ 1)
    (hBase : base = 3 ∨ base = 5)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10)
    (hK : k = (p + n) / 10) (hU : u = (p + 1) % 10 + 1 + k) :
  (u = 9 → p = 7 ∧ a + base = 7 + 9 * beta ∧ ((a + alpha) / 10) = beta ∧ k = 0) ∧
  (u = 1 → p = 9 ∧ a + base = 9 + 9 * beta ∧ ((a + alpha) / 10) = beta ∧ k = 0 ∧ n = 0) ∧
  (u = 2 → p = 9 ∧ a + base = 9 + 9 * beta ∧ ((a + alpha) / 10) = beta ∧ k = 1 ∧ n = 1) ∧
  (u = 3 → p = 10 ∧ a + base = 10 + 9 * beta ∧ ((a + alpha) / 10) = beta ∧ k = 1) ∧
  (u = 4 → (p = 11 ∧ a + base = 11 + 9 * beta ∧ ((a + alpha) / 10) = beta ∧ k = 1) ∨
    (base = 3 ∧ a = 9 ∧ p = 2 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ ((a + alpha) / 10) = 1 ∧ k = 0)) :=
  phase_eleven_ports_scalar base a alpha beta delta p k n u hA hAlpha hDelta hN hBase hBack hP hK hU
#print axioms literal_1
theorem literal_2 (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base = 3 ∨ base = 5)
    (hAi : A i = base + 9 * carry A (V - i))
    (hAlow : carry A (i + 1) = carry A (V - i)) (hPi : P i = 11) :
  ((U (i + 1)) = 9 → (P (i + 1)) = 7 ∧ (A (i + 1)) + base = 7 + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1))) ∧ (carry P (W - (i + 1))) = 0) ∧
  ((U (i + 1)) = 1 → (P (i + 1)) = 9 ∧ (A (i + 1)) + base = 9 + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1))) ∧ (carry P (W - (i + 1))) = 0 ∧ (carry P (W - (i + 2))) = 0) ∧
  ((U (i + 1)) = 2 → (P (i + 1)) = 9 ∧ (A (i + 1)) + base = 9 + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1))) ∧ (carry P (W - (i + 1))) = 1 ∧ (carry P (W - (i + 2))) = 1) ∧
  ((U (i + 1)) = 3 → (P (i + 1)) = 10 ∧ (A (i + 1)) + base = 10 + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1))) ∧ (carry P (W - (i + 1))) = 1) ∧
  ((U (i + 1)) = 4 → ((P (i + 1)) = 11 ∧ (A (i + 1)) + base = 11 + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1))) ∧ (carry P (W - (i + 1))) = 1) ∨
    (base = 3 ∧ (A (i + 1)) = 9 ∧ (P (i + 1)) = 2 ∧ (carry A (V - i)) = 1 ∧ (carry A (V - (i + 1))) = 0 ∧ (carry A (V - (i + 2))) = 0 ∧ (carry A (i + 2)) = 1 ∧ (carry P (W - (i + 1))) = 0)) :=
  same_phase_eleven_ports A P U V W i base hA hP hWV hi hGrowA hGrowP hAP hPU hBase hAi hAlow hPi
#print axioms literal_2
end P196.Research.NinePhaseElevenPortsAudit
