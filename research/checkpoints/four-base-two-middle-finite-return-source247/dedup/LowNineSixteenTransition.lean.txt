import SixNineZeroReturn

namespace P196.Research.LowNineSixteenTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.LowNineSevenTransition P196.Research.SixNineZeroReturn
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


private theorem base_nine_predecessor_lower (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 9 a low alpha beta delta p) : 8 ≤ p := by
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

private theorem sixteen_low_nine_digits (p k n u : Nat)
    (hp : p ≤ 18) (hLower : 8 ≤ p) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : u = (p + 1) % 10 + 6 + k)
    (hValues : u = 6 ∨ u = 8 ∨ u = 9) :
    (u = 6 ∧ p = 9 ∧ k = 0 ∧ n = 0) ∨
    (u = 8 ∧ p = 10 ∧ k = 1) ∨ (u = 9 ∧ p = 11 ∧ k = 1) := by
  have hd := Nat.mod_add_div (p + 1) 10
  by_cases hs : p + 1 < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have hdiv : (p + 1) / 10 = 1 := by omega
    rw [hdiv] at hd
    rcases hValues with h6 | h8 | h9
    · exact Or.inl ⟨h6, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨h8, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨h9, by omega, by omega⟩)

def LowNineSixteenRows (u t r q a b c : Nat) : Prop :=
  (u = 6 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ t = 17 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 8 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1)

theorem same_matched_ancestor_transfer_through_nine
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (hMatch : Matched A V i base) :
    CarryTransfer base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) := by
  obtain ⟨ai, al⟩ := hMatch
  have currentA : carry A (V - i) =
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) / 10 := by
    have he := row_high A V i hA (by omega)
    rw [ai] at he
    exact he
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 :=
    row_high A V (i + 1) hA hi
  have emitP : P (i + 1) = (A (i + 1) + carry A (V - i)) % 10 +
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), al, ai] at he
    exact he
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have he := row_low A (i + 1)
    rw [al] at he
    exact he
  rw [lowA]
  by_cases oldBase : base ≤ 8
  · exact matched_ancestor_transfer_scalar base (A (i + 1)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
      oldBase (hA.2.2.1 (i + 1) hi) (row_bit A V (V - i) hA (Nat.sub_le _ _))
      (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) currentA backA emitP
  · have last : base = 9 := by omega
    subst base
    exact base_nine_transfer_scalar (A (i + 1)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
      (hA.2.2.1 (i + 1) hi) (row_bit A V (V - i) hA (Nat.sub_le _ _))
      (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) currentA backA emitP

theorem same_sixteen_base_nine_ports
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 16) (hMatch : Matched A V i 9)
    (hUValues : U (i + 1) = 6 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9) :
    carry P (i + 1) = 1 ∧
    ((U (i + 1) = 6 ∧ P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 0 ∧
       carry P (W - (i + 2)) = 0 ∧ Matched A V (i + 1) 0) ∨
     (U (i + 1) = 8 ∧ P (i + 1) = 10 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 1) ∨
     (U (i + 1) = 9 ∧ P (i + 1) = 11 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 2)) := by
  have plNext : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have transfer := same_matched_ancestor_transfer_through_nine A P V i 9 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have pLower := base_nine_predecessor_lower (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext] at ep
  have pmod : (16 + carry P (W - (i + 1))) % 10 = 6 + carry P (W - (i + 1)) := by omega
  rw [pmod] at ep
  have pPorts := sixteen_low_nine_digits (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) (hP.2.2.1 (i + 1) (by omega)) pLower
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega) hUValues
  refine ⟨plNext, ?_⟩
  rcases transfer with normal | lowerMismatch | upperMismatch
  · rcases pPorts with ⟨u6, p9, k0, n0⟩ | ⟨u8, p10, k1⟩ | ⟨u9, p11, k1⟩
    · exact Or.inl ⟨u6, p9, k0, n0, by have balance := normal.1; omega, normal.2⟩
    · exact Or.inr (Or.inl ⟨u8, p10, k1, by have balance := normal.1; omega, normal.2⟩)
    · exact Or.inr (Or.inr ⟨u9, p11, k1, by have balance := normal.1; omega, normal.2⟩)
  · have balance := lowerMismatch.2.2.2.2.2
    rcases pPorts with h | h | h <;> omega
  · have balance := upperMismatch.2.2.2.2.2
    rcases pPorts with h | h | h <;> omega

theorem same_low_nine_matched_sixteen_transition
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 16) (hMatch : Matched A V i 9)
    (hRun : StateFrame U L i 9 9 9 1 0 0 0 1 1) :
    (TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    LowNineSixteenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry P (i + 1) = 1 ∧
    ((U (i + 1) = 6 ∧ P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 0 ∧
       carry P (W - (i + 2)) = 0 ∧ Matched A V (i + 1) 0) ∨
     (U (i + 1) = 8 ∧ P (i + 1) = 10 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 1) ∨
     (U (i + 1) = 9 ∧ P (i + 1) = 11 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 2)) ∧
    (U (i + 1) = 6 →
      StateFrame U L (i + 2) 17 14 9 0 1 0 0 0 1 ∧
      P (i + 2) = 7 ∧ carry P (i + 2) = 1 ∧ Matched A V (i + 2) 7 ∧
      RunFrame U L (i + 3) ∧ P (i + 3) = 11 ∧ carry P (i + 3) = 0 ∧
      carry P (W - (i + 3)) = 1 ∧ Matched A V (i + 3) 4) := by
  have room := matched_terminal_room A V i 9 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, ri, uli, tli, rli, uh, th, rh, qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have hNext := same_next_carries_100_reflected_011_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have lower : 6 ≤ U (i + 1) := by
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi] at he
    have hm : (16 + carry P (W - (i + 1))) % 10 = 6 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    omega
  have values : U (i + 1) = 6 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9 := by
    rcases hNext.1 with h | h | h | h | h | h <;> omega
  have ports := same_sixteen_base_nine_ports A P U V W i hA hP hWV room
    hGrowA hGrowP hAP hPU hPi hMatch values
  have no15 : Q U L (i + 1) ≠ 15 := by
    intro q15
    have digits : U (i + 1) = 8 ∧ T U L (i + 1) = 18 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 1 := by
      rcases hNext.1 with h | h | h | h | h | h <;> omega
    have p10Match : P (i + 1) = 10 ∧ Matched A V (i + 1) 1 := by
      rcases ports.2 with h6 | h8 | h9
      · have u6 := h6.1
        omega
      · exact ⟨h8.2.1, h8.2.2.2⟩
      · have u9 := h9.1
        omega
    have roomNext := matched_terminal_room A V (i + 1) 1 room hA0 hGrowA p10Match.2
    have ulAfter : carry U (i + 2) = 0 := by
      have he := row_low U (i + 1)
      rw [digits.1, ulNext] at he
      exact he
    have tlAfter : carry (T U L) (i + 2) = 1 := by
      have he := row_low (T U L) (i + 1)
      rw [digits.2.1, tlNext] at he
      exact he
    have upper : U (i + 2) ≤ 10 := by
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      have he := row_grow P W (i + 1) hP (by omega) hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega), p10Match.1] at he
      have hm := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (show 0 < 10 by decide)
      omega
    have zero : carry (R U L) (L - (i + 2)) = 0 := by
      simpa only [Nat.add_assoc] using same_reflected_r_zero_from_upper_sixteen U L (i + 1)
        hU hT hR (by omega) hU0 hT0 (by simpa only [Nat.add_assoc] using Nat.le_trans upper (show 10 ≤ 16 by decide))
        ulAfter tlAfter digits.2.2.1 digits.2.2.2.1
    omega
  have four : LowNineSixteenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
    rcases hNext.1 with h | h | h | h | h | h
    · have u4 := h.1
      omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact False.elim (no15 h.2.2.2.1)
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨hNext, four, ports.1, ports.2, ?_⟩
  intro u6
  have p9Data : P (i + 1) = 9 ∧ carry P (W - (i + 2)) = 0 ∧ Matched A V (i + 1) 0 := by
    rcases ports.2 with h6 | h8 | h9
    · exact ⟨h6.2.1, h6.2.2.2.1, h6.2.2.2.2⟩
    · have u8 := h8.1
      omega
    · have u9 := h9.1
      omega
  have nextState : StateFrame U L (i + 1) 6 14 9 1 0 0 1 1 1 := by
    rcases four with h6 | h8 | h14 | h9
    · obtain ⟨u, t, r, q, a, b, c⟩ := h6
      exact ⟨u, t, r, ulNext, tlNext, rlNext,
        by simpa only [Nat.add_assoc] using a, by simpa only [Nat.add_assoc] using b,
        by simpa only [Nat.add_assoc] using c, hNext.2.2.2.2 q⟩
    · have u8 := h8.1
      omega
    · have u8 := h14.1
      omega
    · have u9 := h9.1
      omega
  have after := same_six_nine_zero_match_returns_run A P U V W L (i + 1)
    hA hP hU hT hR hQ hB hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0
    hsmall hA0 p9Data.1 ports.1 (by simpa only [Nat.add_assoc] using p9Data.2.1)
    p9Data.2.2 nextState
  simpa only [Nat.add_assoc] using after

#print axioms same_matched_ancestor_transfer_through_nine
#print axioms same_sixteen_base_nine_ports
#print axioms same_low_nine_matched_sixteen_transition
end P196.Research.LowNineSixteenTransition
