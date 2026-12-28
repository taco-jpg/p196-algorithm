import FutureNineFourTransition

namespace P196.Research.ElevenUpperMismatchTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.FutureNineTwoObstruction P196.Research.UniformNineEntry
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

private theorem small_all_high_row_impossible (u t r q a b c : Nat)
    (hu : u ≤ 10) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) : False := by
  have uc : u = 9 ∨ u = 10 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with x | x <;> rcases ac with y | y <;>
    rcases bc with z | z <;> rcases cc with w | w <;>
    subst u a b c t r q <;> simp_all

private theorem nine_predecessor_two_row_impossible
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
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1) (hPh : carry P (W - (i + 1)) = 1) (hUi : U i = 2) (hTi : T U L i = 6) (hRi : R U L i = 14)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 1) (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1)
    (hRh : carry (R U L) (L - (i + 1)) = 1)
    (hFrame : Frame (Q U L) L i) : False := by
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall hFrame
  have uUpper : U (i + 1) ≤ 10 := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), hPl, hPi, hPh] at he
    have pm := Nat.mod_lt (P (i + 1) + 1) (by decide : 0 < 10)
    omega
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, hUi, hUl]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, hTi, hTl]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, hRi, hRl]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 :=
      row_high U L (i + 1) hU (by omega)
    rw [hUh] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [hTh] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [hRh] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  exact small_all_high_row_impossible (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    uUpper (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))
    eu et er emitT emitR emitQ future.1

def UpperPorts (a low delta p k n u : Nat) : Prop :=
  (u = 1 → a = 9 ∧ p = 9 ∧ low = 0 ∧ delta = 1 ∧ k = 0 ∧ n = 0) ∧
  (u = 2 → (a = 10 ∧ p = 0 ∧ k = 0) ∨
    (a = 9 ∧ p = 9 ∧ delta = 1 ∧ k = 1 ∧ n = 1)) ∧
  (u = 3 → a = 11 ∧ p = 1 ∧ low = 1 ∧ k = 0) ∧
  (u = 4 → a = 12 ∧ p = 2 ∧ low = 1 ∧ k = 0) ∧
  (u = 9 → a = 17 ∧ p = 7 ∧ low = 1 ∧ k = 0)

private theorem upper_mismatch_scalar (a delta p k n u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hn : n ≤ 1)
    (hBack : 1 = (a + delta) / 10) (hP : p = a % 10)
    (hK : k = (p + n) / 10) (hU : u = (p + 1) % 10 + 1 + k) :
    UpperPorts a (a / 10) delta p k n u := by
  have ac : a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨
      a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
  have dc : delta = 0 ∨ delta = 1 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases ac with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases dc with rfl | rfl <;> rcases nc with rfl | rfl <;>
    subst p k u <;> unfold UpperPorts <;> omega

theorem same_eleven_upper_mismatch_ports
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
    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1)
    (hPi : P i = 11) (hRun : RunFrame U L i) :
    NextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    U (i + 1) ≠ 2 ∧
    UpperPorts (A (i + 1)) (carry A (i + 2)) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) ∧
    carry P (i + 1) = 1 ∧
    (U (i + 1) = 4 → P (i + 1) = 2 ∧ Matched A V (i + 1) 3 ∧ FourFrame U L (i + 1)) ∧
    (U (i + 1) = 9 → P (i + 1) = 7 ∧ Matched A V (i + 1) 8 ∧ RunFrame U L (i + 1)) := by
  obtain ⟨rows, preserveNine⟩ := same_run_frame_next_rows U L i hU hT hR hQ hB
    (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have backA : 1 = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    have he := row_high A V (i + 1) hA hi
    rw [hAh] at he
    exact he
  have emitP : P (i + 1) = A (i + 1) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at he
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he
  have plNext : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, plNext] at he
    have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have alNext : carry A (i + 2) = A (i + 1) / 10 := by
    have he := row_low A (i + 1)
    rw [hAl, Nat.add_zero] at he
    exact he
  have ports : UpperPorts (A (i + 1)) (carry A (i + 2)) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) := by
    rw [alNext]
    exact upper_mismatch_scalar (A (i + 1)) (carry A (V - (i + 2))) (P (i + 1))
      (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
      (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backA emitP backP emitU
  obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have notTwo : U (i + 1) ≠ 2 := by
    intro u2
    have selected : U (i + 1) = 2 ∧ T U L (i + 1) = 6 ∧ R U L (i + 1) = 14 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧
        carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h | h
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    obtain ⟨_, t6, r14, q9, uh1, th1, rh1⟩ := selected
    rcases ports.2.1 u2 with zero | nine
    · exact zero_predecessor_two_row_impossible P U W L (i + 1) hP hU hT hR hQ hB
        hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
        zero.2.1 u2 t6 r14 ulNext tlNext rlNext uh1 th1 rh1 (future.2 q9)
    · have p9 := nine.2.1
      have lowP : carry P (i + 2) = 1 := by rw [row_low P (i + 1), p9, plNext]
      exact nine_predecessor_two_row_impossible P U W L (i + 1) hP hU hT hR hQ hB
        hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
        p9 lowP nine.2.2.2.2 u2 t6 r14 ulNext tlNext rlNext uh1 th1 rh1 (future.2 q9)
  refine ⟨rows, notTwo, ports, plNext, ?_, ?_⟩
  · intro u4
    obtain ⟨a12, p2, al1, _⟩ := ports.2.2.2.1 u4
    have selected : U (i + 1) = 4 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧
        carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h | h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
    obtain ⟨_, t9, r9, q9, uh0, th0, rh1⟩ := selected
    exact ⟨p2, ⟨by rw [a12, hAh], al1.trans hAh.symm⟩,
      u4, t9, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩
  · intro u9
    obtain ⟨a17, p7, al1, _⟩ := ports.2.2.2.2 u9
    exact ⟨p7, ⟨by rw [a17, hAh], al1.trans hAh.symm⟩, preserveNine u9⟩

#print axioms same_eleven_upper_mismatch_ports
end P196.Research.ElevenUpperMismatchTransition
