import UniformNineEntry
import NineMatchedAncestorPorts

namespace P196.Research.UniformNinePhaseTransitions
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.FutureNineFrame
open P196.Research.FutureNineSevenTransition P196.Research.UniformNineEntry
open P196.Research.NineMatchedAncestorPorts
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

private theorem base_nine_transfer_scalar (a alpha beta delta p : Nat)
    (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (9 + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (9 + 9 * alpha + beta) % 10) :
    CarryTransfer 9 a ((a + alpha) / 10) alpha beta delta p := by
  have ac : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
  have xc : alpha = 0 ∨ alpha = 1 := by omega
  have dc : delta = 0 ∨ delta = 1 := by omega
  rcases ac with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases xc with hX | hX <;> rcases dc with hD | hD <;>
    subst a alpha delta beta p <;> first | decide | (unfold CarryTransfer; omega)

private theorem through_nine_transfer_scalar (base a alpha beta delta p : Nat)
    (hBase : base ≤ 9) (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (base + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10) :
    CarryTransfer base a ((a + alpha) / 10) alpha beta delta p := by
  by_cases prior : base ≤ 8
  · exact matched_ancestor_transfer_scalar base a alpha beta delta p prior hA hAlpha hDelta hCurrent hBack hP
  · have last : base = 9 := by omega
    subst base
    exact base_nine_transfer_scalar a alpha beta delta p hA hAlpha hDelta hCurrent hBack hP

private theorem eleven_nine_p_scalar (p k n : Nat) (hp : p ≤ 18) (hn : n ≤ 1)
    (hk : k = (p + n) / 10) (he : 9 = (p + 1) % 10 + 1 + k) :
    (p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1) := by
  have pc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases pc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases nc with hN | hN <;> subst p n k <;> first | decide | omega

theorem general_eleven_nine_port_scalar (a base alpha beta delta p k n : Nat)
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
  have pk := eleven_nine_p_scalar p k n hp hn hk he
  have transfer := through_nine_transfer_scalar base a alpha beta delta p hBase ha hAlpha hDelta hCurrent hBeta hP
  refine ⟨pk, ?_⟩
  rcases transfer with normal | high | low
  · exact Or.inl ⟨normal.2, normal.1⟩
  · obtain ⟨a9, alpha1, beta0, delta0, low1, pbase⟩ := high
    rcases pk with ⟨p7, _⟩ | ⟨p16, _⟩
    · exact Or.inr (Or.inl ⟨by omega, a9, p7, alpha1, beta0, delta0, low1⟩)
    · omega
  · obtain ⟨a9, alpha0, beta1, delta1, low0, pbase⟩ := low
    rcases pk with ⟨p7, _⟩ | ⟨p16, _⟩
    · omega
    · exact Or.inr (Or.inr ⟨by omega, a9, p16, alpha0, beta1, delta1, low0⟩)


theorem same_eleven_nine_ancestor_port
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
  have backA : carry A (V - (i + 1)) = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high A V (i + 1) hA hi
  have emitP : P (i + 1) = (A (i + 1) + carry A (V - i)) % 10 +
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAlow, hAi] at he
    exact he
  have lowP : carry P (i + 1) = 1 := by
    have hb := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), lowP, hPi] at he
    have hb := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have he := row_low A (i + 1)
    rw [hAlow] at he
    simpa only [Nat.add_assoc] using he
  have currentA : carry A (V - i) =
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) / 10 := by
    have he := row_high A V i hA (by omega)
    rw [hAi] at he
    exact he
  have nine : 9 = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    rw [hUnext] at emitU
    exact emitU
  have ports := general_eleven_nine_port_scalar (A (i + 1)) base (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2)))
    (hA.2.2.1 (i + 1) hi) hBase (row_bit A V (V - i) hA (Nat.sub_le _ _))
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    (hP.2.2.1 (i + 1) (by omega))
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) currentA backA emitP backP nine
  simpa only [← lowA] using ports

private theorem sixteen_nine_p_scalar (p k n : Nat) (hp : p ≤ 18) (hn : n ≤ 1)
    (hk : k = (p + n) / 10) (he : 9 = (p + 1) % 10 + 6 + k) :
    p = 2 ∨ p = 11 := by
  have pc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases pc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases nc with hN | hN <;> subst p n k <;> first | decide | omega

theorem same_sixteen_predecessor_preserves_run_frame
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
    (hPi : P i = 16) (hRun : RunFrame U L i) :
    RunFrame U L (i + 1) ∧ (P (i + 1) = 2 ∨ P (i + 1) = 11) ∧
      carry P (i + 1) = 1 := by
  have next := same_run_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have plNext : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 6 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), plNext, hPi] at he
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hm : (16 + carry P (W - (i + 1))) % 10 = 6 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have lower : 6 ≤ U (i + 1) := by omega
  have u9 : U (i + 1) = 9 := by
    rcases next.1 with h | h | h | h | h | h | h
    all_goals have value := h.1
    all_goals omega
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 :=
    row_high P W (i + 1) hP hi
  have nine : 9 = (P (i + 1) + 1) % 10 + 6 + carry P (W - (i + 1)) := by
    rw [u9] at emitU
    exact emitU
  have cases := sixteen_nine_p_scalar (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) hi)
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP nine
  exact ⟨next.2 u9, cases, plNext⟩

#print axioms general_eleven_nine_port_scalar
#print axioms same_eleven_nine_ancestor_port
#print axioms same_sixteen_predecessor_preserves_run_frame
end P196.Research.UniformNinePhaseTransitions
