import UniformNinePhaseTransitions

namespace P196.Research.SixteenMatchedAncestor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineSevenTransition P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformNinePhaseTransitions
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

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem base_nine_next_values (a alpha beta delta p : Nat)
    (_hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (9 + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (9 + 9 * alpha + beta) % 10)
    (hValues : p = 2 ∨ p = 11) :
    p = 11 ∧ a = 2 + 9 * beta ∧ (a + alpha) / 10 = beta := by
  have hBeta : beta ≤ 1 := by omega
  have ac : alpha = 0 ∨ alpha = 1 := by omega
  have bc : beta = 0 ∨ beta = 1 := by omega
  have dc : delta = 0 ∨ delta = 1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;>
    rcases dc with rfl | rfl <;> rcases hValues with rfl | rfl <;> omega

theorem same_sixteen_matched_ancestor_returns_eleven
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
    (hPi : P i = 16) (hRun : RunFrame U L i)
    (hBaseLo : 7 ≤ base) (hBaseHi : base ≤ 9) (hMatch : Matched A V i base) :
    RunFrame U L (i + 1) ∧ P (i + 1) = 11 ∧ carry P (i + 1) = 1 ∧
    Matched A V (i + 1) (11 - base) ∧ 2 ≤ 11 - base ∧ 11 - base ≤ 4 := by
  have next := same_sixteen_predecessor_preserves_run_frame P U W L i hP hU hT hR hQ hB
    hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have aBound := hA.2.2.1 (i + 1) hi
  have deltaBit := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have ancestor : P (i + 1) = 11 ∧ Matched A V (i + 1) (11 - base) := by
    by_cases prior : base ≤ 8
    · have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP prior hMatch
      rcases transfer with normal | leftWrap | rightWrap
      · obtain ⟨balance, low⟩ := normal
        rcases next.2.1 with p2 | p11
        · omega
        · refine ⟨p11, ?_⟩
          exact ⟨by omega, low⟩
      · obtain ⟨_, _, _, _, _, pbase⟩ := leftWrap
        rcases next.2.1 with p2 | p11 <;> omega
      · obtain ⟨_, _, _, _, _, pbase⟩ := rightWrap
        rcases next.2.1 with p2 | p11 <;> omega
    · have base9 : base = 9 := by omega
      subst base
      obtain ⟨ai, al⟩ := hMatch
      have currentA : carry A (V - i) =
          (9 + 9 * carry A (V - i) + carry A (V - (i + 1))) / 10 := by
        have he := row_high A V i hA (by omega)
        rw [ai] at he
        exact he
      have emitP : P (i + 1) = (A (i + 1) + carry A (V - i)) % 10 +
          (9 + 9 * carry A (V - i) + carry A (V - (i + 1))) % 10 := by
        have he := row_grow A V i hA hi hGrowA
        rw [hAP (i + 1) (by omega), al, ai] at he
        exact he
      obtain ⟨p11, aNext, lowNext⟩ := base_nine_next_values (A (i + 1)) (carry A (V - i))
        (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) aBound
        (row_bit A V (V - i) hA (Nat.sub_le _ _)) deltaBit currentA backA emitP next.2.1
      have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
        have he := row_low A (i + 1)
        rw [al] at he
        exact he
      refine ⟨p11, aNext, ?_⟩
      rw [lowA]
      exact lowNext
  exact ⟨next.1, ancestor.1, next.2.2, ancestor.2, by omega, by omega⟩

#print axioms same_sixteen_matched_ancestor_returns_eleven
end P196.Research.SixteenMatchedAncestor
