import LowNineSixteenTransition

namespace P196.Research.LowNineElevenSevenTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.LowNineSevenTransition P196.Research.SixNineZeroReturn
open P196.Research.TwelveStateExitRestriction P196.Research.TwelveSixPortExclusion
open P196.Research.LowNineSixteenTransition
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


private theorem eleven_seven_digits (p k n u : Nat)
    (hp : p ≤ 18) (hLower : 6 ≤ p) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : u = (p + 1) % 10 + 1 + k)
    (hValues : u = 4 ∨ u = 6 ∨ u = 8 ∨ u = 9) :
    (u = 4 ∧ p = 11 ∧ k = 1) ∨ (u = 6 ∧ p = 13 ∧ k = 1) ∨
    (u = 8 ∧ ((p = 6 ∧ k = 0) ∨ (p = 15 ∧ k = 1))) ∨
    (u = 9 ∧ ((p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1))) := by
  have pc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases pc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases nc with rfl | rfl <;> subst k u <;> simp_all

private theorem five_lower_two_zero_impossible (x t a b : Nat)
    (hx : 5 ≤ x) (ha : a ≤ 1) (hb : b ≤ 1)
    (hxh : (x + a) / 10 = 0) (hth : (t + b) / 10 = 0)
    (ht : t = x % 10 + (x + a) % 10) : False := by
  have hs : x + a < 10 := by omega
  have hxsmall : x < 10 := by omega
  rw [Nat.mod_eq_of_lt hxsmall, Nat.mod_eq_of_lt hs] at ht
  omega

def ElevenSevenPorts (A P U : Nat → Nat) (V W i : Nat) : Prop :=
  (U (i + 1) = 4 ∧ P (i + 1) = 11 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 4) ∨
  (U (i + 1) = 6 ∧ P (i + 1) = 13 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 6) ∨
  (U (i + 1) = 8 ∧
    ((P (i + 1) = 6 ∧ carry P (W - (i + 1)) = 0 ∧ A (i + 1) = 9 ∧
       carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
       carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1) ∨
     (P (i + 1) = 15 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 8))) ∨
  (U (i + 1) = 9 ∧
    ((P (i + 1) = 7 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 0) ∨
     (P (i + 1) = 16 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 9)))

def LowNineElevenSevenRows (u t r q a b c : Nat) : Prop :=
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1)

theorem same_eleven_base_seven_ports
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 11) (hMatch : Matched A V i 7)
    (hUValues : U (i + 1) = 4 ∨ U (i + 1) = 6 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9) :
    carry P (i + 1) = 1 ∧ ElevenSevenPorts A P U V W i := by
  have plNext : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have transfer := same_matched_ancestor_transfer A P V i 7 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have aAfter := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have pLower := base_seven_predecessor_lower (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) aAfter backA transfer
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext] at ep
  have pmod : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
  rw [pmod] at ep
  have pPorts := eleven_seven_digits (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) (hP.2.2.1 (i + 1) (by omega)) pLower
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega) hUValues
  refine ⟨plNext, ?_⟩
  rcases transfer with normal | lowerMismatch | upperMismatch
  · have balance := normal.1
    rcases pPorts with ⟨u4, p11, k1⟩ | ⟨u6, p13, k1⟩ | ⟨u8, pk⟩ | ⟨u9, pk⟩
    · exact Or.inl ⟨u4, p11, k1, by omega, normal.2⟩
    · exact Or.inr (Or.inl ⟨u6, p13, k1, by omega, normal.2⟩)
    · rcases pk with ⟨p6, _k0⟩ | ⟨p15, k1⟩
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨u8, Or.inr ⟨p15, k1, by omega, normal.2⟩⟩))
    · rcases pk with ⟨p7, k0⟩ | ⟨p16, k1⟩
      · exact Or.inr (Or.inr (Or.inr ⟨u9, Or.inl ⟨p7, k0, by omega, normal.2⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u9, Or.inr ⟨p16, k1, by omega, normal.2⟩⟩))
  · obtain ⟨a9, alpha1, beta0, delta0, low1, balance⟩ := lowerMismatch
    rcases pPorts with h4 | h6 | ⟨u8, pk⟩ | h9
    · omega
    · omega
    · rcases pk with ⟨p6, k0⟩ | ⟨p15, _k1⟩
      · exact Or.inr (Or.inr (Or.inl ⟨u8, Or.inl ⟨p6, k0, a9, alpha1, beta0, delta0, low1⟩⟩))
      · omega
    · rcases h9.2 with h7 | h16 <;> omega
  · have balance := upperMismatch.2.2.2.2.2
    rcases pPorts with h4 | h6 | h8 | h9
    · omega
    · omega
    · rcases h8.2 with h6 | h15 <;> omega
    · rcases h9.2 with h7 | h16 <;> omega

theorem same_low_nine_eleven_seven_transition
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 11) (hMatch : Matched A V i 7)
    (hRun : StateFrame U L i 9 9 9 1 0 0 0 1 1) :
    (TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    LowNineElevenSevenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry P (i + 1) = 1 ∧ ElevenSevenPorts A P U V W i ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 4 9 9 1 0 0 0 1 1 ∨
      StateFrame U L (i + 1) 9 9 9 1 0 0 0 1 1) := by
  have room := matched_terminal_room A V i 7 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, ri, uli, tli, rli, uh, th, rh, qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have hNext := same_next_carries_100_reflected_011_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have values : U (i + 1) = 4 ∨ U (i + 1) = 6 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9 := by
    rcases hNext.1 with h | h | h | h | h | h <;> omega
  have ports := same_eleven_base_seven_ports A P U V W i hA hP hWV room hGrowA hGrowP hAP hPU hPi hMatch values
  have noSix : U (i + 1) ≠ 6 := by
    intro u6
    have p13 : P (i + 1) = 13 := by
      rcases ports.2 with h4 | h6 | h8 | h9
      · have u4 := h4.1
        omega
      · exact h6.2.1
      · have u8 := h8.1
        omega
      · have u9 := h9.1
        omega
    have digits : T U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 1 ∧
        carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases hNext.1 with h | h | h | h | h | h <;> omega
    have ulAfter : carry U (i + 2) = 0 := by
      have he := row_low U (i + 1)
      rw [u6, ulNext] at he
      exact he
    have tlAfter : carry (T U L) (i + 2) = 1 := by
      have he := row_low (T U L) (i + 1)
      rw [digits.1, tlNext] at he
      exact he
    have upper : U (i + 2) ≤ 13 := by
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      have he := row_grow P W (i + 1) hP (by omega) hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega), p13] at he
      have hm := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (show 0 < 10 by decide)
      omega
    have zero : carry (R U L) (L - (i + 2)) = 0 := by
      simpa only [Nat.add_assoc] using same_reflected_r_zero_from_upper_sixteen U L (i + 1)
        hU hT hR (by omega) hU0 hT0 (by simpa only [Nat.add_assoc] using Nat.le_trans upper (show 13 ≤ 16 by decide))
        ulAfter tlAfter digits.2.1 digits.2.2.1
    omega
  have eightP : U (i + 1) = 8 → P (i + 1) = 6 ∨ P (i + 1) = 15 := by
    intro u8
    rcases ports.2 with h4 | h6 | h8 | h9
    · have u4 := h4.1
      omega
    · have u6 := h6.1
      omega
    · rcases h8.2 with h6 | h15
      · exact Or.inl h6.1
      · exact Or.inr h15.1
    · have u9 := h9.1
      omega
  have noEightNine : ¬ (U (i + 1) = 8 ∧ Q U L (i + 1) = 9) := by
    rintro ⟨u8, q9⟩
    have cuts : carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 0 := by
      rcases hNext.1 with h | h | h | h | h | h <;> omega
    have lower : 5 ≤ U (i + 2) := by
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      have he := row_grow P W (i + 1) hP (by omega) hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega)] at he
      rcases eightP u8 with p6 | p15
      · rw [p6] at he
        omega
      · rw [p15] at he
        omega
    have ulAfter : carry U (i + 2) = 0 := by
      have he := row_low U (i + 1)
      rw [u8, ulNext] at he
      exact he
    have eu : (U (i + 2) + carry U (L - (i + 3))) / 10 = 0 := by
      have he : carry U (L - (i + 2)) =
          (U (i + 2) + carry U (L - (i + 3))) / 10 := row_high U L (i + 2) hU (by omega)
      rw [cuts.1] at he
      exact he.symm
    have et : (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 = 0 := by
      have he : carry (T U L) (L - (i + 2)) =
          (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 :=
        row_high (T U L) L (i + 2) hT (by omega)
      rw [cuts.2] at he
      exact he.symm
    have emit : T U L (i + 2) = U (i + 2) % 10 +
        (U (i + 2) + carry U (L - (i + 3))) % 10 := by
      simpa only [T, ulAfter, Nat.add_zero] using row_ng U L (i + 2) hU (by omega) hU0
    exact five_lower_two_zero_impossible (U (i + 2)) (T U L (i + 2))
      (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) lower
      (row_bit U L (L - (i + 3)) hU (Nat.sub_le _ _))
      (row_bit (T U L) L (L - (i + 3)) hT (Nat.sub_le _ _)) eu et emit
  have no15 : Q U L (i + 1) ≠ 15 := by
    intro q15
    have digits : U (i + 1) = 8 ∧ T U L (i + 1) = 18 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 1 := by
      rcases hNext.1 with h | h | h | h | h | h <;> omega
    have ulAfter : carry U (i + 2) = 0 := by
      have he := row_low U (i + 1)
      rw [digits.1, ulNext] at he
      exact he
    have tlAfter : carry (T U L) (i + 2) = 1 := by
      have he := row_low (T U L) (i + 1)
      rw [digits.2.1, tlNext] at he
      exact he
    have upper : U (i + 2) ≤ 16 := by
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      have he := row_grow P W (i + 1) hP (by omega) hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega)] at he
      have hm := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (show 0 < 10 by decide)
      rcases eightP digits.1 with p6 | p15
      · rw [p6] at he
        omega
      · rw [p15] at he
        omega
    have zero : carry (R U L) (L - (i + 2)) = 0 := by
      simpa only [Nat.add_assoc] using same_reflected_r_zero_from_upper_sixteen U L (i + 1)
        hU hT hR (by omega) hU0 hT0 (by simpa only [Nat.add_assoc] using upper)
        ulAfter tlAfter digits.2.2.1 digits.2.2.2.1
    omega
  have three : LowNineElevenSevenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
    rcases hNext.1 with h | h | h | h | h | h
    · exact Or.inl h
    · exact False.elim (noSix h.1)
    · exact False.elim (noEightNine ⟨h.1, h.2.2.2.1⟩)
    · exact Or.inr (Or.inl h)
    · exact False.elim (no15 h.2.2.2.1)
    · exact Or.inr (Or.inr h)
  refine ⟨hNext, three, ports.1, ports.2, ?_⟩
  intro q9
  have frame := hNext.2.2.2.2 q9
  rcases three with h4 | h14 | h9
  · obtain ⟨u, t, r, _q, a, b, c⟩ := h4
    exact Or.inl ⟨u, t, r, ulNext, tlNext, rlNext, a, b, c, frame⟩
  · have q14 := h14.2.2.2.1
    omega
  · obtain ⟨u, t, r, _q, a, b, c⟩ := h9
    exact Or.inr ⟨u, t, r, ulNext, tlNext, rlNext, a, b, c, frame⟩

#print axioms same_eleven_base_seven_ports
#print axioms same_low_nine_eleven_seven_transition
end P196.Research.LowNineElevenSevenTransition
