import FutureNineSevenTransition
import SeventeenU26NineForward27

namespace P196.Research.UniformNineEntry
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.SeventeenOneNineNineColumn26
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.SeventeenU26NineForward27
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def NextRows (u t r q uh th rh : Nat) : Prop :=
  (u = 1 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ uh = 1 ∧ th = 0 ∧ rh = 1) ∨
  (u = 2 ∧ t = 6 ∧ r = 14 ∧ q = 9 ∧ uh = 1 ∧ th = 1 ∧ rh = 1) ∨
  (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ uh = 1 ∧ th = 0 ∧ rh = 0) ∨
  (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ uh = 1 ∧ th = 0 ∧ rh = 1) ∨
  (u = 3 ∧ t = 8 ∧ r = 18 ∧ q = 16 ∧ uh = 1 ∧ th = 1 ∧ rh = 0) ∨
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 0 ∧ rh = 1) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 0 ∧ rh = 1)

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

theorem same_run_frame_next_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : RunFrame U L i) :
    NextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (U (i + 1) = 9 → RunFrame U L (i + 1)) := by
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB hi hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 :=
      row_high U L (i + 1) hU (by omega)
    rw [uhNext] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0 := by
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
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := nine_nine_correlated26_rows (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le L (i + 2)))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le L (i + 2)))
    eu et er emitT emitR emitQ future.1
  refine ⟨rows, ?_⟩
  intro unine
  have row : U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
      Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1 := by
    rcases rows with h | h | h | h | h | h | h
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · exact h
  obtain ⟨u9, t9, r9, q9, uh0, th0, rh1⟩ := row
  exact ⟨u9, t9, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩

theorem same_u26_nine_enters_uniform_phase
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) :
    29 ≤ V ∧ 31 ≤ L ∧ P 27 = 11 ∧ carry P 27 = 0 ∧
    carry A 28 = carry A (V - 27) ∧ RunFrame U L 27 ∧
    ((P 25 = 2 ∧ A 27 = 5 + 9 * carry A (V - 27)) ∨
     (P 25 = 11 ∧ A 27 = 3 + 9 * carry A (V - 27))) := by
  obtain ⟨hV29, hL31, _, hP27, hPl27, _, _, hU27, hT27, hR27, hQ27,
      hUh28, hTh28, hRh28, hAl28, hCases⟩ := same_u26_nine_forward27 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26
  have rows26 := same_nine_nine_forward26_seven_rows U L hU hT hR hQ hB (by omega)
    hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
    hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have chosen26 : T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 := by
    rcases rows26 with h | h | h | h | h | h | h
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨hT26, hR26, hQ26⟩ := chosen26
  have ul25 : carry U 25 = 1 := by
    have bit := row_bit U L 24 hU (by omega)
    rw [row_low U 24, hU24]; omega
  have ul26 : carry U 26 = 1 := by rw [row_low U 25, hU25, ul25]
  have ul27 : carry U 27 = 1 := by rw [row_low U 26, hU26, ul26]
  have tl25 : carry (T U L) 25 = 1 := by
    have bit := row_bit (T U L) L 24 hT (by omega)
    rw [row_low (T U L) 24, hT24]; omega
  have tl26 : carry (T U L) 26 = 1 := by rw [row_low (T U L) 25, hT25, tl25]
  have tl27 : carry (T U L) 27 = 1 := by rw [row_low (T U L) 26, hT26, tl26]
  have rl24 : carry (R U L) 24 = 0 := by
    have bit := row_bit (R U L) L 23 hR (by omega)
    rw [row_low (R U L) 23, hR23]; omega
  have rl25 : carry (R U L) 25 = 0 := by rw [row_low (R U L) 24, hR24, rl24]
  have rl26 : carry (R U L) 26 = 0 := by rw [row_low (R U L) 25, hR25, rl25]
  have rl27 : carry (R U L) 27 = 0 := by rw [row_low (R U L) 26, hR26, rl26]
  have frame25 := frame25_from_selected_history (Q U L) L hQ hB (by omega)
    hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
  have frame26 := (frame_next_support_and_nine_preservation (Q U L) L 25 hQ hB
    (by omega) hcQ hcB hcC hsmall frame25).2 hQ26
  have frame27 := (frame_next_support_and_nine_preservation (Q U L) L 26 hQ hB
    (by omega) hcQ hcB hcC hsmall frame26).2 hQ27
  refine ⟨hV29, hL31, hP27, hPl27, hAl28, ?_, ?_⟩
  · exact ⟨hU27, hT27, hR27, ul27, tl27, rl27, hUh28, hTh28, hRh28, frame27⟩
  · rcases hCases with ⟨hp, _, ha⟩ | ⟨hp, _, ha⟩
    · exact Or.inl ⟨hp, ha⟩
    · exact Or.inr ⟨hp, ha⟩

#print axioms same_run_frame_next_rows
#print axioms same_u26_nine_enters_uniform_phase
end P196.Research.UniformNineEntry
