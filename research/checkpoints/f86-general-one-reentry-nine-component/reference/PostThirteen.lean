import ThirteenStateSuccessor

namespace P196.Research.PostThirteenReentry
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.ThirteenStateSuccessor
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


def PostThirteenRows (u t r q a b c : Nat) : Prop :=
  (u = 0 ∧ t = 2 ∧ r = 4 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 1 ∧ t = 3 ∧ r = 6 ∧ q = 14 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 1 ∧ t = 3 ∧ r = 7 ∧ q = 15 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 1 ∧ t = 3 ∧ r = 7 ∧ q = 16 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 1 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0)

private theorem post_thirteen_rows_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    PostThirteenRows u t r q a b c := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [PostThirteenRows]

private theorem high_predecessor_small_output (p n u : Nat)
    (hp : p ≤ 18) (hn : n ≤ 1) (hHigh : 1 = (p + n) / 10)
    (hu : u = p % 10) (hSmall : u ≤ 1) : p = u + 10 := by
  have division := Nat.mod_add_div p 10
  have pd : p / 10 ≤ 1 := by omega
  omega

private theorem zero_state_scalar_impossible (u t r q a b c : Nat)
    (hu : u ≤ 10) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 0)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) : False := by
  have uc : u = 9 ∨ u = 10 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

theorem same_post_thirteen_next_rows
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
    (hPi : P i = 9) (hPl : carry P i = 0) (hPh : carry P (W - i) = 1)
    (hRun : StateFrame U L i 13 7 14 1 0 1 0 0 0) :
    PostThirteenRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    P (i + 1) = U (i + 1) + 10 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have pl0 : carry P (i + 1) = 0 := by rw [row_low P i, hPi, hPl]
  have pk1 : carry P (W - (i + 1)) = 1 := by
    have eq := row_high P W i hP (by omega)
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    rw [hPi, hPh] at eq
    omega
  have emission : U (i + 1) = P (i + 1) % 10 := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), hPi, pl0, pk1] at he
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, ri, rli]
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
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [rhNext] at he
    exact he.symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := post_thirteen_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))
    eu et er emitT emitR emitQ future.1
  have small : U (i + 1) ≤ 1 := by
    rcases rows with h | h | h | h | h <;> have bound := h.1 <;> omega
  have back := row_high P W (i + 1) hP hi
  rw [pk1] at back
  change 1 = (P (i + 1) + carry P (W - (i + 2))) / 10 at back
  have pEq := high_predecessor_small_output (P (i + 1)) (carry P (W - (i + 2))) (U (i + 1))
    (hP.2.2.1 (i + 1) hi) (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) back emission small
  exact ⟨rows, pEq, pl0, pk1, future.2⟩

theorem same_zero_state_impossible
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
    (hPi : P i = 10) (hRun : StateFrame U L i 0 2 4 1 0 1 1 0 0) : False := by
  have pl1 : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl1] at ep
  have hm : (10 + carry P (W - (i + 1))) % 10 = carry P (W - (i + 1)) := by omega
  rw [hm] at ep
  have upper : U (i + 1) ≤ 10 := by
    have pm := Nat.mod_lt (P (i + 1) + 1) (show 0 < 10 by decide)
    omega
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
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  exact zero_state_scalar_impossible (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) upper
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))
    eu et er emitT emitR emitQ future.1

theorem same_post_thirteen_nine_reentry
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
    (hPi : P i = 9) (hPl : carry P i = 0) (hPh : carry P (W - i) = 1)
    (hRun : StateFrame U L i 13 7 14 1 0 1 0 0 0)
    (hQnext : Q U L (i + 1) = 9) :
    StateFrame U L (i + 1) 1 4 9 1 0 1 1 1 0 ∧
    P (i + 1) = 11 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Matched A V i 5 → Matched A V (i + 1) 6) ∧
    (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - (i + 1)) = 0 →
      Matched A V (i + 1) 1) := by
  have result := same_post_thirteen_next_rows P U W L i hP hU hT hR hQ hB hLW (by omega)
    hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hPl hPh hRun
  have pEq := result.2.1
  obtain ⟨ui, ti, ri, uli, tli, rli, _uh, _th, _rh, _future⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, ri, rli]
  have nextFrame := result.2.2.2.2 hQnext
  have chosen : StateFrame U L (i + 1) 1 4 9 1 0 1 1 1 0 := by
    rcases result.1 with h | h | h | h | h
    · obtain ⟨u0, t2, r4, _q9, uh1, th0, rh0⟩ := h
      have p10 : P (i + 1) = 10 := by omega
      exact False.elim (same_zero_state_impossible P U W L (i + 1) hP hU hT hR hQ hB
        hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall p10
        ⟨u0, t2, r4, ulNext, tlNext, rlNext, uh1, th0, rh0, nextFrame⟩)
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
    · obtain ⟨u1, t4, r9, _q9, uh1, th1, rh0⟩ := h
      exact ⟨u1, t4, r9, ulNext, tlNext, rlNext, uh1, th1, rh0, nextFrame⟩
  have u1 := chosen.1
  have p11 : P (i + 1) = 11 := by omega
  refine ⟨chosen, p11, result.2.2.1, result.2.2.2.1, ?_, ?_⟩
  · intro matched
    have transfer := same_matched_ancestor_transfer A P V i 5 hA hi hGrowA hAP (by decide) matched
    rcases transfer with normal | leftWrap | rightWrap
    · have balance := normal.1
      exact ⟨by omega, normal.2⟩
    · have bad := leftWrap.2.2.2.2.2
      omega
    · have bad := rightWrap.2.2.2.2.2
      omega
  · rintro ⟨a9, al1, ah0⟩
    have back := row_high A V (i + 1) hA hi
    rw [ah0] at back
    have bound : A (i + 1) ≤ 9 := by omega
    have ep := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), a9, al1, ah0, p11] at ep
    have small : A (i + 1) + 1 < 10 := by
      by_cases next9 : A (i + 1) = 9
      · rw [next9] at ep
        omega
      · omega
    rw [Nat.mod_eq_of_lt small] at ep
    have next1 : A (i + 1) = 1 := by omega
    have nextLow : carry A (i + 2) = 0 := by rw [row_low A (i + 1), next1, al1]
    refine ⟨?_, ?_⟩
    · simpa only [ah0, Nat.mul_zero, Nat.add_zero] using next1
    · simpa only [ah0] using nextLow

#print axioms same_post_thirteen_next_rows
#print axioms same_zero_state_impossible
#print axioms same_post_thirteen_nine_reentry
end P196.Research.PostThirteenReentry
