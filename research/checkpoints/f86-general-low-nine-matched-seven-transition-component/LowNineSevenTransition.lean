import TwelveThreeRowSupport

namespace P196.Research.LowNineSevenTransition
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


private theorem twelve_next_rows_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    TwelveNextRows u t r q a b c := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨
      u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [TwelveNextRows]

theorem same_next_carries_100_reflected_011_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (ulNext : carry U (i + 1) = 1)
    (tlNext : carry (T U L) (i + 1) = 0)
    (rlNext : carry (R U L) (i + 1) = 0)
    (uhNext : carry U (L - (i + 1)) = 0)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB hi hQ1 hB0 hC0 hsmall qFrame
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 :=
      row_high U L (i + 1) hU (by omega)
    rw [uhNext] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [thNext] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [rhNext] at he
    exact he.symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := twelve_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

private theorem seven_eight_nine_incoming (p k n u : Nat)
    (hp : p ≤ 18) (hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : u = p % 10 + 7 + k)
    (hu : u = 8 ∨ u = 9) :
    (u = 8 ∧ (p = 1 ∨ p = 10)) ∨ (u = 9 ∧ (p = 2 ∨ p = 11)) := by
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    rcases hu with h | h
    · exact Or.inl ⟨h, Or.inl (by omega)⟩
    · exact Or.inr ⟨h, Or.inl (by omega)⟩
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    rcases hu with h | h
    · exact Or.inl ⟨h, Or.inr (by omega)⟩
    · exact Or.inr ⟨h, Or.inr (by omega)⟩

private theorem base_four_predecessor_lower (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 4 a low alpha beta delta p) : 3 ≤ p := by
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

def LowNineSevenRows (u t r q a b c : Nat) : Prop :=
  (u = 8 ∧ t = 17 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 8 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1)

theorem same_seven_base_four_eight_nine_ports
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 7) (hMatch : Matched A V i 4)
    (hUValues : U (i + 1) = 8 ∨ U (i + 1) = 9) :
    carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    ((U (i + 1) = 8 ∧ P (i + 1) = 10 ∧ Matched A V (i + 1) 6) ∨
     (U (i + 1) = 9 ∧ P (i + 1) = 11 ∧ Matched A V (i + 1) 7)) := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0] at ep
  have pSmall : 7 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  have pPorts := seven_eight_nine_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega) hUValues
  have transfer := same_matched_ancestor_transfer A P V i 4 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have lower := base_four_predecessor_lower (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have pValues : P (i + 1) = 10 ∨ P (i + 1) = 11 := by
    rcases pPorts with h | h <;> omega
  have ph1 : carry P (W - (i + 1)) = 1 := by
    rcases pValues with h | h <;> omega
  refine ⟨pl0, ph1, ?_⟩
  rcases transfer with normal | lowerMismatch | upperMismatch
  · rcases pPorts with ⟨u8, p⟩ | ⟨u9, p⟩
    · have p10 : P (i + 1) = 10 := by omega
      exact Or.inl ⟨u8, p10, by have balance := normal.1; omega, normal.2⟩
    · have p11 : P (i + 1) = 11 := by omega
      exact Or.inr ⟨u9, p11, by have balance := normal.1; omega, normal.2⟩
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

theorem same_low_nine_matched_seven_transition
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hMatch : Matched A V i 4)
    (hRun : StateFrame U L i 9 9 9 1 0 0 0 1 1) :
    (TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    LowNineSevenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    ((U (i + 1) = 8 ∧ P (i + 1) = 10 ∧ Matched A V (i + 1) 6) ∨
     (U (i + 1) = 9 ∧ P (i + 1) = 11 ∧ Matched A V (i + 1) 7)) ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 8 17 14 1 0 0 0 0 1 ∨
      StateFrame U L (i + 1) 9 9 9 1 0 0 0 1 1) := by
  have room := matched_terminal_room A V i 4 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, ri, uli, tli, rli, uh, th, rh, qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have hNext := same_next_carries_100_reflected_011_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have lower : 7 ≤ U (i + 1) := by
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi] at he
    have hs : 7 + carry P (W - (i + 1)) < 10 := by omega
    rw [Nat.mod_eq_of_lt hs] at he
    omega
  have uValues : U (i + 1) = 8 ∨ U (i + 1) = 9 := by
    rcases hNext.1 with h | h | h | h | h | h <;> omega
  have hPorts := same_seven_base_four_eight_nine_ports A P U V W i hA hP hWV room
    hGrowA hGrowP hAP hPU hPi hMatch uValues
  have no15 : Q U L (i + 1) ≠ 15 := by
    intro q15
    have digits : U (i + 1) = 8 ∧ T U L (i + 1) = 18 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 1 := by
      rcases hNext.1 with h | h | h | h | h | h <;> omega
    have p10Match : P (i + 1) = 10 ∧ Matched A V (i + 1) 6 := by
      rcases hPorts.2.2 with h8 | h9
      · exact ⟨h8.2.1, h8.2.2⟩
      · have u9 := h9.1
        omega
    have roomNext := matched_terminal_room A V (i + 1) 6 room hA0 hGrowA p10Match.2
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
  have three : LowNineSevenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
    rcases hNext.1 with h | h | h | h | h | h
    · have u4 := h.1
      omega
    · have u6 := h.1
      omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (no15 h.2.2.2.1)
    · exact Or.inr (Or.inr h)
  refine ⟨hNext, three, hPorts.1, hPorts.2.1, hPorts.2.2, ?_⟩
  intro q9
  have frame := hNext.2.2.2.2 q9
  rcases three with h8 | h14 | h9
  · obtain ⟨u, t, r, _q, a, b, c⟩ := h8
    exact Or.inl ⟨u, t, r, ulNext, tlNext, rlNext, a, b, c, frame⟩
  · have bad := h14.2.2.2.1
    omega
  · obtain ⟨u, t, r, _q, a, b, c⟩ := h9
    exact Or.inr ⟨u, t, r, ulNext, tlNext, rlNext, a, b, c, frame⟩

#print axioms same_next_carries_100_reflected_011_rows
#print axioms same_seven_base_four_eight_nine_ports
#print axioms same_low_nine_matched_seven_transition
end P196.Research.LowNineSevenTransition
