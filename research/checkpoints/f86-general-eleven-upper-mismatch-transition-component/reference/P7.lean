import FutureNineFrame
import SeventeenOneNineNineColumn26

namespace P196.Research.FutureNineSevenTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneNineNineColumn26
open P196.Research.FutureNineFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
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

def RunFrame (U : Nat → Nat) (L i : Nat) : Prop :=
  U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ Frame (Q U L) L i

private theorem seven_predecessor_scalar
    (p k n : Nat) (hp : p ≤ 18) (hn : n ≤ 1)
    (hk : k = (p + n) / 10) (he : 9 = p % 10 + 7 + k) :
    p = 2 ∨ p = 11 := by
  by_cases hSmall : p < 10
  · have hMod : p % 10 = p := Nat.mod_eq_of_lt hSmall
    rw [hMod] at he
    have hpTwo : p ≤ 2 := by omega
    have hkZero : k = 0 := by
      rw [hk]
      exact Nat.div_eq_of_lt (by omega)
    omega
  · have hpDiv : p / 10 = 1 := by omega
    have hkOne : k = 1 := by omega
    have hMod := Nat.mod_add_div p 10
    rw [hpDiv] at hMod
    rw [hkOne] at he
    omega

theorem same_seven_predecessor_preserves_run_frame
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
    (hPi : P i = 7) (hRun : RunFrame U L i) :
    RunFrame U L (i + 1) ∧ (P (i + 1) = 2 ∨ P (i + 1) = 11) ∧
      carry P (i + 1) = 0 := by
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have plNext : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have phNextBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le W (i + 1))
  have pMod : (7 + carry P (W - (i + 1))) % 10 =
      7 + carry P (W - (i + 1)) := Nat.mod_eq_of_lt (by omega)
  have emitP : U (i + 1) = P (i + 1) % 10 + 7 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP hi hGrowP
    simpa only [hPU (i + 1) (by omega), plNext, Nat.add_zero, hPi, pMod, Nat.add_assoc] using he
  have uLower : 7 ≤ U (i + 1) := by omega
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
  have row : U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
      Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1 := by
    rcases rows with h | h | h | h | h | h | h
    · have bad := h.1
      omega
    · have bad := h.1
      omega
    · have bad := h.1
      omega
    · have bad := h.1
      omega
    · have bad := h.1
      omega
    · have bad := h.1
      omega
    · exact h
  obtain ⟨u9, t9, r9, q9, uh0, th0, rh1⟩ := row
  have ph : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 :=
    row_high P W (i + 1) hP hi
  have emitNine : 9 = P (i + 1) % 10 + 7 + carry P (W - (i + 1)) := by
    rw [u9] at emitP
    exact emitP
  have pValues := seven_predecessor_scalar (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) hi)
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le W (i + 2))) ph emitNine
  refine ⟨?_, pValues, plNext⟩
  exact ⟨u9, t9, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩

#print axioms same_seven_predecessor_preserves_run_frame
end P196.Research.FutureNineSevenTransition

