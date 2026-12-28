import FutureNineFourTransition

namespace P196.Research.TwoLowerMismatchTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry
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

private theorem lower_mismatch_scalar (a p k n u : Nat)
    (ha : a ≤ 9) (hk : k ≤ 1) (hn : n ≤ 1)
    (hp : p = (a + 1) % 10 + 9) (hK : k = (p + n) / 10)
    (hU : u = p % 10 + 2 + k) (hu : u ≤ 9) :
    a + 3 = u ∧ p = a + 10 ∧ (a + 1) / 10 = 0 ∧ k = 1 := by
  by_cases a9 : a = 9
  · subst a
    have p9 : p = 9 := by simpa only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using hp
    rw [p9] at hU
    omega
  · have aSmall : a + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt aSmall] at hp
    have pDiv : p / 10 = 1 := by omega
    have division := Nat.mod_add_div p 10
    rw [pDiv] at division
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem same_two_lower_mismatch_returns_match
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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 1)
    (hAh : carry A (V - (i + 1)) = 0)
    (hPi : P i = 2) (hRun : RunFrame U L i) :
    TwoNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    A (i + 1) + 3 = U (i + 1) ∧ P (i + 1) = A (i + 1) + 10 ∧
    carry P (i + 1) = 0 ∧ Matched A V (i + 1) (A (i + 1)) ∧
    (U (i + 1) = 4 → P (i + 1) = 11 ∧ Matched A V (i + 1) 1 ∧ FourFrame U L (i + 1)) ∧
    (U (i + 1) = 9 → P (i + 1) = 16 ∧ Matched A V (i + 1) 6 ∧ RunFrame U L (i + 1)) := by
  obtain ⟨rows, preserveNine⟩ := same_run_frame_next_rows U L i hU hT hR hQ hB
    (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have uBound : U (i + 1) ≤ 9 := by
    rcases rows with h | h | h | h | h | h | h <;> have hval := h.1 <;> omega
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have aBound : A (i + 1) ≤ 9 := by rw [hAh] at backA; omega
  have emitP : P (i + 1) = (A (i + 1) + 1) % 10 + 9 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at he
    exact he
  have plNext : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = P (i + 1) % 10 + 2 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, plNext, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : 2 + carry P (W - (i + 1)) < 10)] at he
    simpa only [Nat.add_assoc] using he
  obtain ⟨sumA, sumP, lowA, _⟩ := lower_mismatch_scalar (A (i + 1)) (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
    aBound kBit (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) emitP backP emitU uBound
  have alNext : carry A (i + 2) = 0 := by
    have he := row_low A (i + 1)
    rw [hAl] at he
    exact he.trans lowA
  have matched : Matched A V (i + 1) (A (i + 1)) := by
    constructor
    · simp only [hAh, Nat.mul_zero, Nat.add_zero]
    · exact alNext.trans hAh.symm
  have reduced : TwoNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
    rcases rows with h | h | h | h | h | h | h
    · have bad := h.1; omega
    · have bad := h.1; omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  refine ⟨reduced, sumA, sumP, plNext, matched, ?_, ?_⟩
  · intro u4
    have a1 : A (i + 1) = 1 := by omega
    have selected : U (i + 1) = 4 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧
        carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases reduced with h | h | h | h | h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
    obtain ⟨_, t9, r9, q9, uh0, th0, rh1⟩ := selected
    obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, qFrame⟩ := hRun
    have future := frame_next_support_and_nine_preservation (Q U L) L i hQ hB
      (by omega) hQ1 hB0 hC0 hsmall qFrame
    have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
    have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
    have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
    exact ⟨by omega, by simpa only [a1] using matched,
      u4, t9, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩
  · intro u9
    have a6 : A (i + 1) = 6 := by omega
    exact ⟨by omega, by simpa only [a6] using matched, preserveNine u9⟩

#print axioms same_two_lower_mismatch_returns_match
end P196.Research.TwoLowerMismatchTransition
