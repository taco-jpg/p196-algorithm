import TwelveSixPortExclusion

namespace P196.Research.TwelveThreeRowSupport
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.TwelveStateExitRestriction P196.Research.TwelveSixPortExclusion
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

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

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


private theorem two_nine_incoming (p k n : Nat)
    (hp : p ≤ 18) (hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : 9 = p % 10 + 2 + k) :
    (p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1) := by
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    exact Or.inl ⟨by omega, by omega⟩
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    exact Or.inr ⟨by omega, by omega⟩

private theorem six_lower_two_zero_impossible (x t a b : Nat)
    (hx : 6 ≤ x) (ha : a ≤ 1) (hb : b ≤ 1)
    (hxh : (x + a) / 10 = 0) (hth : (t + b) / 10 = 0)
    (ht : t = x % 10 + (x + a) % 10) : False := by
  have hs : x + a < 10 := by omega
  have hxsmall : x < 10 := by omega
  rw [Nat.mod_eq_of_lt hxsmall, Nat.mod_eq_of_lt hs] at ht
  omega

private theorem base_three_excludes_sixteen (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 3 a low alpha beta delta p) : p ≠ 16 := by
  intro p16
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

def TwelveThreeRows (u t r q a b c : Nat) : Prop :=
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1)

theorem same_six_predecessor_excludes_two_zero_cuts
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hPi : P i = 6)
    (hUi : U i = 8) (hUl : carry U i = 1)
    (hUh : carry U (L - (i + 1)) = 0)
    (hTh : carry (T U L) (L - (i + 1)) = 0) : False := by
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega), hPi] at ep
  have pSmall : 6 + carry P (W - (i + 1)) < 10 := by omega
  rw [Nat.mod_eq_of_lt pSmall] at ep
  have lower : 6 ≤ U (i + 1) := by omega
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, hUi, hUl]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by
    have he := row_high U L (i + 1) hU (by omega)
    change carry U (L - (i + 1)) =
      (U (i + 1) + carry U (L - (i + 2))) / 10 at he
    rw [hUh] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0 := by
    have he := row_high (T U L) L (i + 1) hT (by omega)
    change carry (T U L) (L - (i + 1)) =
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 at he
    rw [hTh] at he
    exact he.symm
  have emit : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  exact six_lower_two_zero_impossible (U (i + 1)) (T U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) lower
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)) eu et emit

theorem same_two_base_three_nine_port
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2) (hMatch : Matched A V i 3) (hU9 : U (i + 1) = 9) :
    P (i + 1) = 7 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0 ∧
    Matched A V (i + 1) 4 := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0, hU9] at ep
  have pSmall : 2 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  have pPorts := two_nine_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have transfer := same_matched_ancestor_transfer A P V i 3 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have no16 := base_three_excludes_sixteen (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have p7 : P (i + 1) = 7 := by omega
  have ph0 : carry P (W - (i + 1)) = 0 := by omega
  refine ⟨p7, pl0, ph0, ?_⟩
  rcases transfer with normal | lowerMismatch | upperMismatch
  · exact ⟨by have balance := normal.1; omega, normal.2⟩
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

theorem same_twelve_matched_three_rows
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hA0 : A 0 ≤ 9) (hPi : P i = 2) (hMatch : Matched A V i 3)
    (hRun : StateFrame U L i 12 4 9 0 0 0 0 1 1) :
    ((TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    Q U L (i + 1) ≠ 15 ∧ Q U L (i + 1) ≠ 16 ∧
    (Q U L (i + 1) ≠ 9 → Q U L (i + 1) = 14 ∧ U (i + 1) = 8 ∧
      P (i + 1) = 6 ∧ Matched A V (i + 1) 3 ∧
      carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0)) ∧ U (i + 1) ≠ 6) ∧
    TwelveThreeRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (U (i + 1) = 9 → P (i + 1) = 7 ∧ carry P (i + 1) = 0 ∧
      carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 4) ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 4 9 9 1 0 0 0 1 1 ∨
      StateFrame U L (i + 1) 9 9 9 1 0 0 0 1 1) := by
  have prior := same_twelve_matched_excludes_six_and_fifteen A P U V W L i hA hP hU hT hR hQ hB
    hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hRun
  have room := matched_terminal_room A V i 3 hi hA0 hGrowA hMatch
  have hNext := same_twelve_state_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have noEightNine : ¬ (U (i + 1) = 8 ∧ Q U L (i + 1) = 9) := by
    rintro ⟨u8, q9⟩
    have cuts : carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 0 := by
      have rows := prior.1.1
      rcases rows with h | h | h | h | h | h <;> omega
    obtain ⟨p6, _pl0, _ph0, matched⟩ := same_two_base_three_eight_port A P U V W i
      hA hP hWV room hGrowA hGrowP hAP hPU hPi hMatch u8
    have roomNext := matched_terminal_room A V (i + 1) 3 room hA0 hGrowA matched
    exact same_six_predecessor_excludes_two_zero_cuts P U W L (i + 1) hP hU hT
      hLW (by omega) hGrowP hPU hU0 p6 u8 hNext.2.1 cuts.1 cuts.2
  have three : TwelveThreeRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
    rcases prior.1.1 with h | h | h | h | h | h
    · exact Or.inl h
    · exact False.elim (prior.2 h.1)
    · exact False.elim (noEightNine ⟨h.1, h.2.2.2.1⟩)
    · exact Or.inr (Or.inl h)
    · exact False.elim (prior.1.2.1 h.2.2.2.1)
    · exact Or.inr (Or.inr h)
  refine ⟨prior, three, ?_, ?_⟩
  · intro u9
    exact same_two_base_three_nine_port A P U V W i hA hP hWV room hGrowA hGrowP hAP hPU hPi hMatch u9
  · intro q9
    have frame := hNext.2.2.2.2 q9
    rcases three with h4 | h8 | h9
    · obtain ⟨u, t, r, _q, a, b, c⟩ := h4
      exact Or.inl ⟨u, t, r, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1, a, b, c, frame⟩
    · have bad := h8.2.2.2.1
      omega
    · obtain ⟨u, t, r, _q, a, b, c⟩ := h9
      exact Or.inr ⟨u, t, r, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1, a, b, c, frame⟩

#print axioms same_six_predecessor_excludes_two_zero_cuts
#print axioms same_two_base_three_nine_port
#print axioms same_twelve_matched_three_rows
end P196.Research.TwelveThreeRowSupport
