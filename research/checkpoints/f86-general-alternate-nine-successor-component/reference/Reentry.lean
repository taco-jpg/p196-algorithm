import FutureNineFourTransition

namespace P196.Research.FourReentryNoExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineTwoTransition
open P196.Research.FutureNineFourTransition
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

private theorem two_or_eleven_scalar (v low ell p k n u : Nat)
    (hv : v = 2 ∨ v = 11) (hell : ell ≤ 1) (hp : p ≤ 18) (hn : n ≤ 1)
    (hlow : low = (v + ell) / 10) (hk : k = (p + n) / 10)
    (hu : u = (p + low) % 10 + (v + k) % 10) :
    u ≤ 12 ∧ (u = 4 → p = 2 ∨ p = 11) := by
  have kb : k ≤ 1 := by omega
  rcases hv with v2 | v11
  · have low0 : low = 0 := by omega
    rw [v2, low0, Nat.add_zero] at hu
    have small : 2 + k < 10 := by omega
    rw [Nat.mod_eq_of_lt small] at hu
    by_cases ps : p < 10
    · rw [Nat.mod_eq_of_lt ps] at hu
      constructor
      · omega
      · intro u4
        exact Or.inl (by omega)
    · have pd : p / 10 = 1 := by omega
      have division := Nat.mod_add_div p 10
      rw [pd] at division
      constructor
      · omega
      · intro u4
        exact Or.inr (by omega)
  · have low1 : low = 1 := by omega
    rw [v11, low1] at hu
    have vm : (11 + k) % 10 = 1 + k := by omega
    rw [vm] at hu
    by_cases ps : p < 9
    · have small : p + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt small] at hu
      constructor
      · omega
      · intro u4
        exact Or.inl (by omega)
    · by_cases p9 : p = 9
      · subst p
        change u = 0 + (1 + k) at hu
        constructor
        · omega
        · omega
      · have pd : (p + 1) / 10 = 1 := by omega
        have division := Nat.mod_add_div (p + 1) 10
        rw [pd] at division
        constructor
        · omega
        · intro u4
          exact Or.inr (by omega)

theorem same_two_or_eleven_next_bound
    (P U : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2 ∨ P i = 11) :
    U (i + 1) ≤ 12 ∧ (U (i + 1) = 4 → P (i + 1) = 2 ∨ P (i + 1) = 11) := by
  have backP := row_high P W (i + 1) hP hi
  have emitU := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega)] at emitU
  exact two_or_eleven_scalar (P i) (carry P (i + 1)) (carry P i) (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
    hPi (row_bit P W i hP (by omega)) (hP.2.2.1 (i + 1) hi)
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) (row_low P i) backP emitU

private theorem four_reentry_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 12) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

theorem same_four_reentry_forces_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11)
    (hRun : StateFrame U L i 4 9 9 0 1 0 1 0 1) :
    Q U L (i + 1) = 9 ∧
    (StateFrame U L (i + 1) 9 9 9 0 1 0 1 0 1 ∨
      StateFrame U L (i + 1) 12 4 9 0 1 0 0 0 1) := by
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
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
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have bound := (same_two_or_eleven_next_bound P U W i hP hi hGrowP hPU hPi).1
  have rows := four_reentry_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) bound
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le L (i + 2)))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le L (i + 2)))
    eu et er emitT emitR emitQ future.1
  rcases rows with h | h
  · obtain ⟨u9, t9, r9, q9, uh1, th0, rh1⟩ := h
    exact ⟨q9, Or.inl ⟨u9, t9, r9, ulNext, tlNext, rlNext, uh1, th0, rh1, future.2 q9⟩⟩
  · obtain ⟨u12, t4, r9, q9, uh0, th0, rh1⟩ := h
    exact ⟨q9, Or.inr ⟨u12, t4, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩⟩

theorem same_four_frame_four_port_continues_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 2 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11) (hRun : FourFrame U L i)
    (hU4 : U (i + 1) = 4) (hQ9 : Q U L (i + 1) = 9) :
    Q U L (i + 2) = 9 ∧
    (StateFrame U L (i + 2) 9 9 9 0 1 0 1 0 1 ∨
      StateFrame U L (i + 2) 12 4 9 0 1 0 0 0 1) := by
  have pNext := (same_two_or_eleven_next_bound P U W i hP (by omega) hGrowP hPU hPi).2 hU4
  have previous := (same_four_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun).2 hQ9
  have nextState : StateFrame U L (i + 1) 4 9 9 0 1 0 1 0 1 := by
    rcases previous with h2 | h3 | h4
    · have bad := h2.1; omega
    · have bad := h3.1; omega
    · exact h4
  have result := same_four_reentry_forces_nine P U W L (i + 1) hP hU hT hR hQ hB
    hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall pNext nextState
  simpa only [Nat.add_assoc] using result

#print axioms same_two_or_eleven_next_bound
#print axioms same_four_reentry_forces_nine
#print axioms same_four_frame_four_port_continues_nine
end P196.Research.FourReentryNoExit
