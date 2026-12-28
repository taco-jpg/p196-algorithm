import UniformNineEntry

namespace P196.Research.UniformElevenTwoExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.UniformNineEntry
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

theorem two_six_fourteen_next_u_lower
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hUi : U i = 2) (hTi : T U L i = 6) (hRi : R U L i = 14)
    (hUl : carry U i = 1) (hTl : carry (T U L) i = 1) (hRl : carry (R U L) i = 0)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1)
    (hRh : carry (R U L) (L - (i + 1)) = 1)
    (hFrame : Frame (Q U L) L i) :
    11 ≤ U (i + 1) := by
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB hi hQ1 hB0 hC0 hsmall hFrame
  have bad : ¬ U (i + 1) ≤ 10 := by
    intro uUpper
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
  omega

private theorem eleven_two_port_scalar (p k n : Nat)
    (hp : p ≤ 18) (hn : n ≤ 1)
    (hk : k = (p + n) / 10) (hu : 2 = (p + 1) % 10 + 1 + k) :
    (p = 0 ∧ k = 0) ∨ (p = 9 ∧ k = 1 ∧ n = 1) := by
  have kc : k = 0 ∨ k = 1 := by omega
  rcases kc with rfl | rfl
  · exact Or.inl ⟨by omega, rfl⟩
  · have p9 : p = 9 := by omega
    exact Or.inr ⟨p9, rfl, by omega⟩

theorem same_eleven_predecessor_not_two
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
    (hPi : P i = 11) (hRun : RunFrame U L i) :
    U (i + 1) ≠ 2 := by
  intro hTwo
  have rows := same_run_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have state : T U L (i + 1) = 6 ∧ R U L (i + 1) = 14 ∧ Q U L (i + 1) = 9 ∧
      carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
      carry (R U L) (L - (i + 2)) = 1 := by
    rcases rows.1 with a | a | a | a | a | a | a
    · have wrong := a.1; omega
    · obtain ⟨_, t6, r14, q9, uh1, th1, rh1⟩ := a
      exact ⟨t6, r14, q9, uh1, th1, rh1⟩
    · have wrong := a.1; omega
    · have wrong := a.1; omega
    · have wrong := a.1; omega
    · have wrong := a.1; omega
    · have wrong := a.1; omega
  obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, frame⟩ := hRun
  have nextFrame := (frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall frame).2 state.2.2.1
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have lower := two_six_fourteen_next_u_lower U L (i + 1) hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hTwo state.1 state.2.1 ulNext tlNext rlNext
    state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2 nextFrame
  have lowP : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP hi
  have emitU : 2 = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), hTwo, lowP, hPi] at he
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have ports := eleven_two_port_scalar (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) hi)
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP emitU
  have upper : U (i + 2) ≤ 10 := by
    by_cases interior : i + 2 < W
    · have he := row_grow P W (i + 1) hP interior hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega)] at he
      have digit := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (by decide : 0 < 10)
      rcases ports with ⟨p0, _⟩ | ⟨p9, _, n1⟩
      · have nextLow : carry P (i + 2) = 0 := by
          have e := row_low P (i + 1)
          rw [p0, lowP] at e
          exact e
        have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
        rw [p0, nextLow] at he
        omega
      · have nextLow : carry P (i + 2) = 1 := by
          have e := row_low P (i + 1)
          rw [p9, lowP] at e
          exact e
        rw [p9, nextLow, n1] at he
        omega
    · have edge : i + 2 = W := by omega
      have emitted : nextColumns P W W = 1 + output P 0 := by
        simp [nextColumns, hGrowP, columnSum, reflected, extended, show 0 < W by omega]
      have joined := hPU W (by omega)
      have digit := output_bounded P 0
      rw [edge]
      omega
  have lower' : 11 ≤ U (i + 2) := by simpa only [Nat.add_assoc] using lower
  omega

#print axioms two_six_fourteen_next_u_lower
#print axioms same_eleven_predecessor_not_two
end P196.Research.UniformElevenTwoExclusion
