import OneReentryNine

namespace P196.Research.AlternateNineSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FourReentryNoExit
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


def AlternateNextRows (u t r q a b c : Nat) : Prop :=
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 14 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 16 ∧ t = 12 ∧ r = 4 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 16 ∧ t = 13 ∧ r = 6 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 16 ∧ t = 13 ∧ r = 7 ∧ q = 15 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 16 ∧ t = 13 ∧ r = 7 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 17 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0)

private theorem alternate_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 17) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 0)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    AlternateNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [AlternateNextRows]

private theorem incoming_phase_upper (p0 p low k u : Nat)
    (hp0 : p0 = 2 ∨ p0 = 7 ∨ p0 = 11 ∨ p0 = 16)
    (hk : k ≤ 1)
    (he : u = (p + low) % 10 + (p0 + k) % 10) : u ≤ 17 := by
  have hm := Nat.mod_lt (p + low) (show 0 < 10 by decide)
  rcases hp0 with h | h | h | h <;> omega

private theorem seven_sixteen_incoming (p k n : Nat)
    (hp : p ≤ 18) (hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : 16 = p % 10 + 7 + k) :
    (p = 9 ∧ k = 0) ∨ (p = 18 ∧ k = 1) := by
  have hm := Nat.mod_lt p (show 0 < 10 by decide)
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · have hmod := Nat.mod_eq_of_lt hs
    rw [hmod] at he
    exact Or.inl ⟨by omega, by omega⟩
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    exact Or.inr ⟨by omega, by omega⟩

private theorem matched_one_six_excludes_eighteen
    (base a low alpha beta delta p : Nat)
    (hBase : base = 1 ∨ base = 6) (ha : a ≤ 18) (hd : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p) : p ≠ 18 := by
  intro p18
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    rcases hBase with b1 | b6 <;> omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · have balance := upperMismatch.2.2.2.2.2
    omega

private theorem upper_sixteen_small_incoming (p k n u : Nat)
    (hp : p ≤ 9) (hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10)
    (he : u = (p + 1) % 10 + 6 + k) :
    u ≤ 15 ∧ (u = 9 → p = 2 ∧ k = 0) ∧ (u = 14 → p = 7 ∧ k = 0) := by
  by_cases p9 : p = 9
  · have hm : (p + 1) % 10 = 0 := by rw [p9]
    rw [hm] at he
    exact ⟨by omega, by omega, by omega⟩
  · have hs : p + 1 < 10 := by omega
    have km : k = 0 := by omega
    rw [Nat.mod_eq_of_lt hs] at he
    exact ⟨by omega, by omega, by omega⟩

private theorem alternate_exit_is_sixteen (u t r q a b c : Nat)
    (hRows : AlternateNextRows u t r q a b c) (hq : q ≠ 9) : u = 16 := by
  rcases hRows with h | h | h | h | h | h | h <;> omega

theorem same_alternate_nine_next_rows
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
    (hPi : P i = 2 ∨ P i = 7 ∨ P i = 11 ∨ P i = 16)
    (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0) :
    AlternateNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 1 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega)] at ep
  have upper := incoming_phase_upper (P i) (P (i + 1)) (carry P (i + 1))
    (carry P (W - (i + 1))) (U (i + 1)) hPi
    (row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)) ep
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, ri, rli]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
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
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 0 := by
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
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := alternate_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) upper
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

theorem same_alternate_two_eleven_returns_nine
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
    (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0) :
    StateFrame U L (i + 1) 9 9 9 0 0 1 1 1 0 := by
  have pValues : P i = 2 ∨ P i = 7 ∨ P i = 11 ∨ P i = 16 := by omega
  obtain ⟨rows, ul, tl, rl, preserve⟩ := same_alternate_nine_next_rows P U W L i
    hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall pValues hRun
  have upper := (same_two_or_eleven_next_bound P U W i hP hi hGrowP hPU hPi).1
  rcases rows with h | h | h | h | h | h | h
  · obtain ⟨u9, t9, r9, q9, uh, th, rh⟩ := h
    exact ⟨u9, t9, r9, ul, tl, rl, uh, th, rh, preserve q9⟩
  all_goals omega

theorem same_alternate_matched_seven_exit_port
    (A P U : Nat → Nat) (V W L i base : Nat)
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
    (hPi : P i = 7) (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0)
    (hBase : base = 1 ∨ base = 6) (hMatched : Matched A V i base)
    (hExit : Q U L (i + 1) ≠ 9) :
    U (i + 1) = 16 ∧ P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧
    carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) (9 - base) ∧
    ((T U L (i + 1) = 13 ∧ R U L (i + 1) = 6 ∧ Q U L (i + 1) = 14 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
        carry (R U L) (L - (i + 2)) = 1) ∨
      (T U L (i + 1) = 13 ∧ R U L (i + 1) = 7 ∧ Q U L (i + 1) = 15 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 0) ∨
      (T U L (i + 1) = 13 ∧ R U L (i + 1) = 7 ∧ Q U L (i + 1) = 16 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
        carry (R U L) (L - (i + 2)) = 1)) := by
  have rows := (same_alternate_nine_next_rows P U W L i hP hU hT hR hQ hB hLW (by omega)
    hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall (Or.inr (Or.inl hPi)) hRun).1
  have u16 := alternate_exit_is_sixteen _ _ _ _ _ _ _ rows hExit
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 :=
    row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0, u16] at ep
  have psmall : 7 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt psmall] at ep
  have pPorts := seven_sixteen_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP (by omega) hMatched
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have no18 := matched_one_six_excludes_eighteen base (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    hBase (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer
  have p9 : P (i + 1) = 9 := by omega
  have ph0 : carry P (W - (i + 1)) = 0 := by omega
  have matchNext : Matched A V (i + 1) (9 - base) := by
    rcases transfer with normal | lowerMismatch | upperMismatch
    · exact ⟨by have balance := normal.1; omega, normal.2⟩
    · have balance := lowerMismatch.2.2.2.2.2
      omega
    · have balance := upperMismatch.2.2.2.2.2
      omega
  refine ⟨u16, p9, pl0, ph0, matchNext, ?_⟩
  rcases rows with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)
  · omega

theorem same_alternate_upper_sixteen_returns_matched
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
    (hPi : P i = 16) (hRun : StateFrame U L i 9 9 9 0 0 1 1 1 0)
    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1) :
    (StateFrame U L (i + 1) 9 9 9 0 0 1 1 1 0 ∧ P (i + 1) = 2 ∧
      Matched A V (i + 1) 3) ∨
    (StateFrame U L (i + 1) 14 9 9 0 0 1 1 1 0 ∧ P (i + 1) = 7 ∧
      Matched A V (i + 1) 8) := by
  obtain ⟨rows, ul, tl, rl, preserve⟩ := same_alternate_nine_next_rows P U W L i
    hP hU hT hR hQ hB hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
    (Or.inr (Or.inr (Or.inr hPi))) hRun
  have epA := row_grow A V i hA hi hGrowA
  rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at epA
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at epA
  have pSmall : P (i + 1) ≤ 9 := by
    have hm := Nat.mod_lt (A (i + 1)) (show 0 < 10 by decide)
    omega
  have pl1 : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl1] at ep
  have hm : (16 + carry P (W - (i + 1))) % 10 = 6 + carry P (W - (i + 1)) := by omega
  rw [hm] at ep
  obtain ⟨upper, port9, port14⟩ := upper_sixteen_small_incoming (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) pSmall pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have backA : 1 = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    have he : carry A (V - (i + 1)) =
        (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
    rw [hAh] at he
    exact he
  have aBit := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have aBound := hA.2.2.1 (i + 1) hi
  have adiv := Nat.mod_add_div (A (i + 1)) 10
  have aLow : carry A (i + 2) = A (i + 1) / 10 := by
    simpa only [hAl, Nat.add_zero] using row_low A (i + 1)
  rcases rows with h | h | h | h | h | h | h
  · obtain ⟨u9, t9, r9, q9, uh, th, rh⟩ := h
    have p2 := (port9 u9).1
    refine Or.inl ⟨⟨u9, t9, r9, ul, tl, rl, uh, th, rh, preserve q9⟩, p2, ?_⟩
    constructor
    · rw [hAh]
      omega
    · rw [hAh]
      change carry A (i + 2) = 1
      omega
  · obtain ⟨u14, t9, r9, q9, uh, th, rh⟩ := h
    have p7 := (port14 u14).1
    refine Or.inr ⟨⟨u14, t9, r9, ul, tl, rl, uh, th, rh, preserve q9⟩, p7, ?_⟩
    constructor
    · rw [hAh]
      omega
    · rw [hAh]
      change carry A (i + 2) = 1
      omega
  all_goals omega

#print axioms same_alternate_nine_next_rows
#print axioms same_alternate_two_eleven_returns_nine
#print axioms same_alternate_matched_seven_exit_port
#print axioms same_alternate_upper_sixteen_returns_matched
end P196.Research.AlternateNineSuccessor
