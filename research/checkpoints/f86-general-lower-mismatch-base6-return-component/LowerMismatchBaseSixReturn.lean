import TwoLowerMismatchTransition
import UniformNinePhaseTransitions

namespace P196.Research.LowerMismatchBaseSixReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNinePhaseTransitions P196.Research.TwoLowerMismatchTransition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

theorem same_sixteen_base_six_returns_eleven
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
    (hPi : P i = 16) (hRun : RunFrame U L i) (hMatch : Matched A V i 6) :
    RunFrame U L (i + 1) ∧ P (i + 1) = 11 ∧ carry P (i + 1) = 1 ∧
    Matched A V (i + 1) 5 := by
  obtain ⟨nextRun, values, lowP⟩ := same_sixteen_predecessor_preserves_run_frame
    P U W L i hP hU hT hR hQ hB hLW (by omega) hGrowP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have transfer := same_matched_ancestor_transfer A P V i 6 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have deltaBit := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  rcases transfer with normal | leftWrap | rightWrap
  · obtain ⟨balance, lowA⟩ := normal
    rcases values with p2 | p11
    · omega
    · exact ⟨nextRun, p11, lowP, by omega, lowA⟩
  · obtain ⟨_, _, _, _, _, pbase⟩ := leftWrap
    rcases values with p2 | p11 <;> omega
  · obtain ⟨_, _, _, _, _, pbase⟩ := rightWrap
    rcases values with p2 | p11 <;> omega

theorem same_lower_mismatch_nine_returns_eleven_in_two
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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 1)
    (hAh : carry A (V - (i + 1)) = 0)
    (hPi : P i = 2) (hRun : RunFrame U L i) (hNextNine : U (i + 1) = 9) :
    RunFrame U L (i + 2) ∧ P (i + 2) = 11 ∧ carry P (i + 2) = 1 ∧
    Matched A V (i + 2) 5 := by
  obtain ⟨_, _, _, _, _, _, nine⟩ := same_two_lower_mismatch_returns_match
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW (by omega) hGrowA hGrowP hAP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hAi hAl hAh hPi hRun
  obtain ⟨p16, matched6, nextRun⟩ := nine hNextNine
  exact same_sixteen_base_six_returns_eleven A P U V W L (i + 1) hA hP hU hT hR hQ hB
    hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall p16 nextRun matched6

#print axioms same_sixteen_base_six_returns_eleven
#print axioms same_lower_mismatch_nine_returns_eleven_in_two
end P196.Research.LowerMismatchBaseSixReturn
