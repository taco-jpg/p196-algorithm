import FutureNineTwoTransition

namespace P196.Research.FutureNineFourTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineTwoTransition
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

def StateFrame (U : Nat → Nat) (L i u t r ul tl rl uh th rh : Nat) : Prop :=
  U i = u ∧ T U L i = t ∧ R U L i = r ∧
  carry U i = ul ∧ carry (T U L) i = tl ∧ carry (R U L) i = rl ∧
  carry U (L - (i + 1)) = uh ∧ carry (T U L) (L - (i + 1)) = th ∧
  carry (R U L) (L - (i + 1)) = rh ∧ Frame (Q U L) L i

def FourNextRows (u t r q uh th rh : Nat) : Prop :=
  (u = 2 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 0 ∧ rh = 1) ∨
  (u = 3 ∧ t = 6 ∧ r = 14 ∧ q = 9 ∧ uh = 0 ∧ th = 1 ∧ rh = 1) ∨
  (u = 4 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ uh = 0 ∧ th = 0 ∧ rh = 0) ∨
  (u = 4 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ uh = 0 ∧ th = 0 ∧ rh = 1) ∨
  (u = 4 ∧ t = 8 ∧ r = 18 ∧ q = 16 ∧ uh = 0 ∧ th = 1 ∧ rh = 0) ∨
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ uh = 1 ∧ th = 0 ∧ rh = 1)

private theorem four_next_rows_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    FourNextRows u t r q a b c := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [FourNextRows]

theorem same_four_frame_next_rows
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
    (hRun : FourFrame U L i) :
    FourNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 2 4 9 0 1 0 0 0 1 ∨
      StateFrame U L (i + 1) 3 6 14 0 1 0 0 1 1 ∨
      StateFrame U L (i + 1) 4 9 9 0 1 0 1 0 1) := by
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB hi hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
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
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := four_next_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le L (i + 2)))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le L (i + 2)))
    eu et er emitT emitR emitQ future.1
  refine ⟨rows, ?_⟩
  intro q9
  have qNextFrame := future.2 q9
  rcases rows with h | h | h | h | h | h
  · obtain ⟨u2, t4, r9, _, uh0, th0, rh1⟩ := h
    exact Or.inl ⟨u2, t4, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, qNextFrame⟩
  · obtain ⟨u3, t6, r14, _, uh0, th1, rh1⟩ := h
    exact Or.inr (Or.inl ⟨u3, t6, r14, ulNext, tlNext, rlNext, uh0, th1, rh1, qNextFrame⟩)
  · have bad := h.2.2.2.1; omega
  · have bad := h.2.2.2.1; omega
  · have bad := h.2.2.2.1; omega
  · obtain ⟨u4, t9, r9, _, uh1, th0, rh1⟩ := h
    exact Or.inr (Or.inr ⟨u4, t9, r9, ulNext, tlNext, rlNext, uh1, th0, rh1, qNextFrame⟩)

#print axioms same_four_frame_next_rows
end P196.Research.FutureNineFourTransition
