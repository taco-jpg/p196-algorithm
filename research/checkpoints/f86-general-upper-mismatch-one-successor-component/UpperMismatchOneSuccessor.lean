import ElevenUpperMismatchTransition

namespace P196.Research.UpperMismatchOneSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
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

def OneNextRows (u t r q uh th rh : Nat) : Prop :=
  (u = 9 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ uh = 1 ∧ th = 0 ∧ rh = 0) ∨
  (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 1 ∧ rh = 1) ∨
  (u = 13 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ uh = 1 ∧ th = 0 ∧ rh = 1) ∨
  (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ uh = 0 ∧ th = 1 ∧ rh = 0) ∨
  (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ uh = 0 ∧ th = 1 ∧ rh = 1) ∨
  (u = 14 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ uh = 1 ∧ th = 0 ∧ rh = 0)

private theorem one_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    OneNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
      u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [OneNextRows]

private theorem upper_one_port_scalar (a delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : 1 = (a + delta) / 10)
    (hP : p = a % 10) (hU : u = (p + 1) % 10 + 9)
    (hValues : u = 12 ∨ u = 13) : a = u ∧ p + 10 = u ∧ a / 10 = 1 := by
  by_cases a9 : a = 9
  · subst a
    have p9 : p = 9 := hP
    rw [p9] at hU
    omega
  · have aDiv : a / 10 = 1 := by omega
    have division := Nat.mod_add_div a 10
    rw [aDiv, ← hP] at division
    have small : p + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt small] at hU
    exact ⟨by omega, by omega, aDiv⟩

theorem same_upper_one_successor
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
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1) :
    OneNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (Q U L (i + 1) = 9 →
      (P (i + 1) = 2 ∧ Matched A V (i + 1) 3 ∧ StateFrame U L (i + 1) 12 4 9 0 0 0 0 1 1) ∨
      (P (i + 1) = 3 ∧ Matched A V (i + 1) 4 ∧ StateFrame U L (i + 1) 13 7 14 0 0 0 1 0 1)) := by
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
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
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := one_next_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) (by omega))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le L (i + 2)))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le L (i + 2)))
    eu et er emitT emitR emitQ future.1
  have emitP : P (i + 1) = A (i + 1) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at he
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at he
    exact he
  have backA : 1 = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    have he := row_high A V (i + 1) hA hi
    rw [hAh] at he
    exact he
  have alNext : carry A (i + 2) = A (i + 1) / 10 := by
    have he := row_low A (i + 1)
    rw [hAl, Nat.add_zero] at he
    exact he
  refine ⟨rows, ?_⟩
  intro q9
  have uValues : U (i + 1) = 12 ∨ U (i + 1) = 13 := by
    rcases rows with h | h | h | h | h | h
    · have bad := h.2.2.2.1; omega
    · exact Or.inl h.1
    · exact Or.inr h.1
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
  obtain ⟨aEq, pEq, aDiv⟩ := upper_one_port_scalar (A (i + 1))
    (carry A (V - (i + 2))) (P (i + 1)) (U (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    backA emitP emitU uValues
  have lowA : carry A (i + 2) = 1 := alNext.trans aDiv
  have qNextFrame := future.2 q9
  rcases rows with h | h | h | h | h | h
  · have bad := h.2.2.2.1; omega
  · obtain ⟨u12, t4, r9, _, uh0, th1, rh1⟩ := h
    have a12 : A (i + 1) = 12 := aEq.trans u12
    exact Or.inl ⟨by omega, ⟨by rw [a12, hAh], lowA.trans hAh.symm⟩,
      u12, t4, r9, ulNext, tlNext, rlNext, uh0, th1, rh1, qNextFrame⟩
  · obtain ⟨u13, t7, r14, _, uh1, th0, rh1⟩ := h
    have a13 : A (i + 1) = 13 := aEq.trans u13
    exact Or.inr ⟨by omega, ⟨by rw [a13, hAh], lowA.trans hAh.symm⟩,
      u13, t7, r14, ulNext, tlNext, rlNext, uh1, th0, rh1, qNextFrame⟩
  · have bad := h.2.2.2.1; omega
  · have bad := h.2.2.2.1; omega
  · have bad := h.2.2.2.1; omega

#print axioms same_upper_one_successor
end P196.Research.UpperMismatchOneSuccessor
