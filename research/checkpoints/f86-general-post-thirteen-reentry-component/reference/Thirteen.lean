import FourReentryNoExit

namespace P196.Research.ThirteenStateSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts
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

def ThirteenNextRows (u t r q a b c : Nat) : Prop :=
  (u = 13 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 13 ∧ t = 8 ∧ r = 16 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 13 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 13 ∧ t = 8 ∧ r = 17 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 1)

private theorem three_incoming_scalar (p k n u : Nat)
    (hp : p ≤ 18) (hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (hU : u = p % 10 + 3 + k) :
    u ≤ 13 ∧ (u = 13 → p = 9 ∧ k = 1) := by
  have pm := Nat.mod_lt p (show 0 < 10 by decide)
  have division := Nat.mod_add_div p 10
  constructor
  · omega
  · intro u13
    have km : k = 1 := by omega
    have mm : p % 10 = 9 := by omega
    have pd : p / 10 ≤ 1 := by omega
    exact ⟨by omega, km⟩

private theorem thirteen_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 13) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    ThirteenNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [ThirteenNextRows]

private theorem thirteen_exit_tail_impossible (x y z a b c bt br : Nat)
    (hx : x ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hxq : (x + a) / 10 = 1)
    (hyq : bt = (y + b) / 10) (hzq : br = (z + c) / 10)
    (ey : y = (x + 1) % 10 + (x + a) % 10)
    (ez : z = y % 10 + (y + b) % 10)
    (hBad : bt = 1 ∨ br = 1) : False := by
  have x9 : x = 9 := by omega
  have a1 : a = 1 := by omega
  have y0 : y = 0 := by simpa only [x9, a1, Nat.reduceAdd, Nat.reduceMod] using ey
  have bs : b < 10 := by omega
  have zb : z = b := by simpa only [y0, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt bs] using ez
  omega

theorem same_thirteen_state_next_predecessor_nine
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
    (hPi : P i = 3) (hRun : StateFrame U L i 13 7 14 0 0 0 1 0 1) :
    ThirteenNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pk := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have pn := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have backP := row_high P W (i + 1) hP hi
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0] at ep
  simp only [Nat.add_zero] at ep
  have small : 3 + carry P (W - (i + 1)) < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at ep
  have emission : U (i + 1) = P (i + 1) % 10 + 3 + carry P (W - (i + 1)) := by
    simpa only [Nat.add_assoc] using ep
  have incoming := three_incoming_scalar (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) (hP.2.2.1 (i + 1) hi) pk pn backP emission
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, ri, rli]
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
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := thirteen_next_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) incoming.1
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _))
    eu et er emitT emitR emitQ future.1
  have u13 : U (i + 1) = 13 := by
    rcases rows with h | h | h | h <;> exact h.1
  exact ⟨rows, (incoming.2 u13).1, pl0, (incoming.2 u13).2, future.2⟩

private theorem thirteen_actual_exit_tail_impossible
    (U : Nat → Nat) (L j : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hj : j + 1 < L) (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (u13 : U j = 13) (t8 : T U L j = 8)
    (ul1 : carry U j = 1) (tl0 : carry (T U L) j = 0)
    (uh1 : carry U (L - (j + 1)) = 1)
    (hBad : carry (T U L) (L - (j + 1)) = 1 ∨ carry (R U L) (L - (j + 1)) = 1)
    (hBound : U (j + 1) ≤ 9) : False := by
  have ulNext : carry U (j + 1) = 1 := by rw [row_low U j, u13, ul1]
  have tlNext : carry (T U L) (j + 1) = 0 := by rw [row_low (T U L) j, t8, tl0]
  have eu := row_high U L (j + 1) hU hj
  rw [uh1] at eu
  have et := row_high (T U L) L (j + 1) hT hj
  have er := row_high (R U L) L (j + 1) hR hj
  have emitT : T U L (j + 1) = (U (j + 1) + 1) % 10 +
      (U (j + 1) + carry U (L - (j + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (j + 1) hU hj hU0
  have emitR : R U L (j + 1) = T U L (j + 1) % 10 +
      (T U L (j + 1) + carry (T U L) (L - (j + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (j + 1) hT hj hT0
  exact thirteen_exit_tail_impossible (U (j + 1)) (T U L (j + 1)) (R U L (j + 1))
    (carry U (L - (j + 2))) (carry (T U L) (L - (j + 2))) (carry (R U L) (L - (j + 2)))
    (carry (T U L) (L - (j + 1))) (carry (R U L) (L - (j + 1))) hBound
    (row_bit U L (L - (j + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (j + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (j + 2)) hR (Nat.sub_le _ _)) eu.symm et er emitT emitR hBad

theorem same_thirteen_state_preserves_nine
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
    (hPi : P i = 3) (hRun : StateFrame U L i 13 7 14 0 0 0 1 0 1) :
    StateFrame U L (i + 1) 13 7 14 1 0 1 0 0 0 ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 := by
  have result := same_thirteen_state_next_predecessor_nine P U W L i hP hU hT hR hQ hB
    hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have p9 := result.2.1
  have pl0 := result.2.2.1
  have ph1 := result.2.2.2.1
  have pl2 : carry P (i + 2) = 0 := by rw [row_low P (i + 1), p9, pl0]
  have ph2 : carry P (W - (i + 2)) = 1 := by
    have eq := row_high P W (i + 1) hP (by omega)
    have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
    rw [p9, ph1] at eq
    change 1 = (9 + carry P (W - (i + 2))) / 10 at eq
    omega
  have uAfter : U (i + 2) = P (i + 2) % 10 := by
    have eq := row_grow P W (i + 1) hP (by omega) hGrowP
    rw [hPU (i + 2) (by omega), p9, pl2, ph2] at eq
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using eq
  have upper : U (i + 2) ≤ 9 := by
    have pm := Nat.mod_lt (P (i + 2)) (show 0 < 10 by decide)
    omega
  obtain ⟨ui, ti, ri, uli, tli, rli, _uh, _th, _rh, _future⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i, ri, rli]
  have reject : U (i + 1) = 13 → T U L (i + 1) = 8 → carry U (L - (i + 2)) = 1 →
      (carry (T U L) (L - (i + 2)) = 1 ∨ carry (R U L) (L - (i + 2)) = 1) → False := by
    intro u13 t8 uh1 bad
    exact thirteen_actual_exit_tail_impossible U L (i + 1) hU hT hR (by omega)
      hU0 hT0 u13 t8 ulNext tlNext uh1 bad upper
  rcases result.1 with h | h | h | h
  · obtain ⟨u13, t7, r14, q9, uh0, th0, rh0⟩ := h
    exact ⟨⟨u13, t7, r14, ulNext, tlNext, rlNext, uh0, th0, rh0, result.2.2.2.2 q9⟩,
      p9, pl0, ph1⟩
  · exact False.elim (reject h.1 h.2.1 h.2.2.2.2.1 (Or.inr h.2.2.2.2.2.2))
  · exact False.elim (reject h.1 h.2.1 h.2.2.2.2.1 (Or.inl h.2.2.2.2.2.1))
  · exact False.elim (reject h.1 h.2.1 h.2.2.2.2.1 (Or.inl h.2.2.2.2.2.1))

theorem same_thirteen_state_ancestor_ports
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
    (hPi : P i = 3) (hRun : StateFrame U L i 13 7 14 0 0 0 1 0 1) :
    StateFrame U L (i + 1) 13 7 14 1 0 1 0 0 0 ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    (Matched A V i 4 → Matched A V (i + 1) 5) ∧
    (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - (i + 1)) = 0 →
      A (i + 1) = 9 ∧ carry A (i + 2) = 1 ∧ carry A (V - (i + 2)) = 0) := by
  have result := same_thirteen_state_preserves_nine P U W L i hP hU hT hR hQ hB
    hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have p9 := result.2.1
  refine ⟨result.1, p9, result.2.2.1, result.2.2.2, ?_, ?_⟩
  · intro matched
    have transfer := same_matched_ancestor_transfer A P V i 4 hA hi hGrowA hAP (by decide) matched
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
    rw [hAP (i + 1) (by omega), a9, al1, ah0, p9] at ep
    have notSmall : A (i + 1) < 9 → False := by
      intro lt9
      have small : A (i + 1) + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt small] at ep
      omega
    have next9 : A (i + 1) = 9 := by omega
    have nextLow : carry A (i + 2) = 1 := by rw [row_low A (i + 1), next9, al1]
    have nextHigh : carry A (V - (i + 2)) = 0 := by
      have bit := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
      rw [next9] at back
      change 0 = (9 + carry A (V - (i + 2))) / 10 at back
      omega
    exact ⟨next9, nextLow, nextHigh⟩

#print axioms same_thirteen_state_next_predecessor_nine
#print axioms same_thirteen_state_preserves_nine
#print axioms same_thirteen_state_ancestor_ports
end P196.Research.ThirteenStateSuccessor
