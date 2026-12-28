import LowNineSevenTransition

namespace P196.Research.SixNineZeroReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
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


private theorem base_eight_predecessor_lower (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 8 a low alpha beta delta p) : 7 ≤ p := by
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

private theorem eight_incoming_low_digit (p k n u : Nat)
    (hp : p ≤ 18) (hLower : 7 ≤ p) (_hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (hu : u ≤ 9)
    (he : u = p % 10 + 8 + k) : p = 10 ∧ u = 9 := by
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    exact ⟨by omega, by omega⟩

private theorem six_nine_next_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 17 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 18 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

private theorem seventeen_next_scalar (u t r q a b c : Nat)
    (hLower : 7 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
  have uc : u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

private theorem base_seven_predecessor_lower (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 7 a low alpha beta delta p) : 6 ≤ p := by
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

private theorem seven_incoming_nine_digit (p k n : Nat)
    (hp : p ≤ 18) (hLower : 6 ≤ p) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : 9 = p % 10 + 7 + k) :
    p = 11 ∧ k = 1 := by
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    exact ⟨by omega, by omega⟩

theorem same_matched_eight_cannot_have_state_eighteen
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hMatch : Matched A V i 8)
    (hState : StateFrame U L i 18 16 14 0 1 0 0 1 1) : False := by
  have room := matched_terminal_room A V i 8 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, _ri, uli, tli, _rli, uh, th, rh, _qFrame⟩ := hState
  have transfer := same_matched_ancestor_transfer A P V i 8 hA room hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA room
  have pLower := base_eight_predecessor_lower (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) room) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have plNext : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pAfter := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have pBack : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have eu : carry U (L - (i + 1)) =
      (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
  rw [uh] at eu
  have upper : U (i + 1) ≤ 9 := by omega
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext] at ep
  have small : 8 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt small] at ep
  obtain ⟨_p10, u9⟩ := eight_incoming_low_digit (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) (hP.2.2.1 (i + 1) (by omega))
    pLower pbit pAfter pBack upper (by omega)
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have ubit := row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _)
  have uAfter : carry U (L - (i + 2)) = 0 := by omega
  have t9 : T U L (i + 1) = 9 := by
    have he := row_ng U L (i + 1) hU (by omega) hU0
    change T U L (i + 1) = _ at he
    simpa only [u9, ulNext, uAfter] using he
  have et : carry (T U L) (L - (i + 1)) =
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
    row_high (T U L) L (i + 1) hT (by omega)
  rw [th, t9] at et
  have tbit := row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _)
  have tAfter : carry (T U L) (L - (i + 2)) = 1 := by omega
  have r0 : R U L (i + 1) = 0 := by
    have he := row_ng (T U L) L (i + 1) hT (by omega) hT0
    change R U L (i + 1) = _ at he
    simpa only [t9, tlNext, tAfter] using he
  have er : carry (R U L) (L - (i + 1)) =
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
    row_high (R U L) L (i + 1) hR (by omega)
  rw [rh, r0] at er
  have rbit := row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)
  omega

theorem same_seventeen_seven_match_returns_run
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hMatch : Matched A V i 7)
    (hState : StateFrame U L i 17 14 9 0 1 0 0 0 1) :
    RunFrame U L (i + 1) ∧ P (i + 1) = 11 ∧
    carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 4 := by
  have room := matched_terminal_room A V i 7 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, ri, uli, tli, rli, uh, th, rh, qFrame⟩ := hState
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
    rw [uh] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [th] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [rh] at he
    exact he.symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have lower : 7 ≤ U (i + 1) := by
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi] at he
    have hs : 7 + carry P (W - (i + 1)) < 10 := by omega
    rw [Nat.mod_eq_of_lt hs] at he
    omega
  obtain ⟨u9, t9, r9, q9, a0, b0, c1⟩ := seventeen_next_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    lower (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ
  have transfer := same_matched_ancestor_transfer A P V i 7 hA room hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA room
  have pLower := base_seven_predecessor_lower (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) room) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have plNext : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext, u9] at ep
  have pSmall : 7 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  obtain ⟨p11, ph1⟩ := seven_incoming_nine_digit (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pLower
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have matchNext : Matched A V (i + 1) 4 := by
    rcases transfer with normal | lowerMismatch | upperMismatch
    · exact ⟨by have balance := normal.1; omega, normal.2⟩
    · have balance := lowerMismatch.2.2.2.2.2
      omega
    · have balance := upperMismatch.2.2.2.2.2
      omega
  exact ⟨⟨u9, t9, r9, ulNext, tlNext, rlNext,
    by simpa only [Nat.add_assoc] using a0, by simpa only [Nat.add_assoc] using b0,
    by simpa only [Nat.add_assoc] using c1, future.2 q9⟩, p11, plNext, ph1, matchNext⟩

theorem same_six_nine_zero_match_returns_run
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 9) (hPl : carry P i = 1)
    (hPh : carry P (W - (i + 1)) = 0) (hMatch : Matched A V i 0)
    (hState : StateFrame U L i 6 14 9 1 0 0 1 1 1) :
    StateFrame U L (i + 1) 17 14 9 0 1 0 0 0 1 ∧
    P (i + 1) = 7 ∧ carry P (i + 1) = 1 ∧ Matched A V (i + 1) 7 ∧
    RunFrame U L (i + 2) ∧ P (i + 2) = 11 ∧
    carry P (i + 2) = 0 ∧ carry P (W - (i + 2)) = 1 ∧ Matched A V (i + 2) 4 := by
  have room := matched_terminal_room A V i 0 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, ri, uli, tli, rli, uh, th, rh, qFrame⟩ := hState
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
    rw [uh] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [th] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [rh] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := six_nine_next_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) (by omega))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  have plNext : carry P (i + 1) = 1 := by rw [row_low P i, hPi, hPl]
  have pBack : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  rw [hPh] at pBack
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext, hPh] at ep
  have transfer := same_matched_ancestor_transfer A P V i 0 hA room hGrowA hAP (by decide) hMatch
  have matchNext : Matched A V (i + 1) (P (i + 1)) := by
    rcases transfer with normal | lowerMismatch | upperMismatch
    · exact ⟨by have balance := normal.1; omega, normal.2⟩
    · have balance := lowerMismatch.2.2.2.2.2
      omega
    · have balance := upperMismatch.2.2.2.2.2
      omega
  rcases rows with ⟨u17, t14, r9, q9, a0, b0, c1⟩ | ⟨u18, t16, r14, q9, a0, b1, c1⟩
  · have p7 : P (i + 1) = 7 := by omega
    rw [p7] at matchNext
    have nextState : StateFrame U L (i + 1) 17 14 9 0 1 0 0 0 1 :=
      ⟨u17, t14, r9, ulNext, tlNext, rlNext, by simpa only [Nat.add_assoc] using a0,
        by simpa only [Nat.add_assoc] using b0, by simpa only [Nat.add_assoc] using c1, future.2 q9⟩
    have after := same_seventeen_seven_match_returns_run A P U V W L (i + 1)
      hA hP hU hT hR hQ hB hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0
      hsmall hA0 p7 matchNext nextState
    refine ⟨nextState, p7, plNext, matchNext, ?_⟩
    simpa only [Nat.add_assoc] using after
  · have p8 : P (i + 1) = 8 := by omega
    rw [p8] at matchNext
    have nextState : StateFrame U L (i + 1) 18 16 14 0 1 0 0 1 1 :=
      ⟨u18, t16, r14, ulNext, tlNext, rlNext, by simpa only [Nat.add_assoc] using a0,
        by simpa only [Nat.add_assoc] using b1, by simpa only [Nat.add_assoc] using c1, future.2 q9⟩
    exact False.elim (same_matched_eight_cannot_have_state_eighteen A P U V W L (i + 1)
      hA hP hU hT hR hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hA0 p8 matchNext nextState)

#print axioms same_matched_eight_cannot_have_state_eighteen
#print axioms same_seventeen_seven_match_returns_run
#print axioms same_six_nine_zero_match_returns_run
end P196.Research.SixNineZeroReturn
