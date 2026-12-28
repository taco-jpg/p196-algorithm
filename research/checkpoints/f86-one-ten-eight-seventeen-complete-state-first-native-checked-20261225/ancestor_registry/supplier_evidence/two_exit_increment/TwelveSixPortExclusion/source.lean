import TwelveStateExitRestriction

namespace P196.Research.TwelveSixPortExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.TwelveStateExitRestriction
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


private theorem six_tail_reflected_zero (x y z a b c : Nat)
    (hx : x ≤ 16) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hxh : (x + a) / 10 = 1) (hyh : (y + b) / 10 = 1)
    (hy : y = x % 10 + (x + a) % 10)
    (hz : z = (y + 1) % 10 + (y + b) % 10) :
    (z + c) / 10 = 0 := by
  have xc : x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨
      x = 14 ∨ x = 15 ∨ x = 16 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases xc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst y z <;> simp_all

private theorem two_six_incoming (p k n : Nat)
    (hp : p ≤ 18) (hk : k ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : 6 = p % 10 + 2 + k) :
    (p = 4 ∧ k = 0) ∨ (p = 13 ∧ k = 1) := by
  have hd := Nat.mod_add_div p 10
  by_cases hs : p < 10
  · rw [Nat.mod_eq_of_lt hs] at he
    exact Or.inl ⟨by omega, by omega⟩
  · have hdiv : p / 10 = 1 := by omega
    rw [hdiv] at hd
    exact Or.inr ⟨by omega, by omega⟩

private theorem base_three_four_thirteen_ports
    (a low alpha beta delta p : Nat) (ha : a ≤ 18) (hd : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 3 a low alpha beta delta p)
    (hValues : p = 4 ∨ p = 13) :
    (p = 4 ∧ a = 1 + 9 * beta ∧ low = beta) ∨
    (p = 13 ∧ a = 9 ∧ low = 0 ∧ delta = 1) := by
  rcases hTransfer with normal | lowerMismatch | upperMismatch
  · have hb : beta ≤ 1 := by omega
    have balance := normal.1
    rcases hValues with p4 | p13
    · exact Or.inl ⟨p4, by omega, normal.2⟩
    · omega
  · have balance := lowerMismatch.2.2.2.2.2
    omega
  · obtain ⟨a9, _alpha0, _beta1, delta1, low0, p13⟩ := upperMismatch
    exact Or.inr ⟨p13, a9, low0, delta1⟩

theorem same_reflected_r_zero_from_upper_sixteen
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 1 < L) (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (upper : U (i + 1) ≤ 16)
    (ul0 : carry U (i + 1) = 0) (tl1 : carry (T U L) (i + 1) = 1)
    (hUh : carry U (L - (i + 1)) = 1)
    (hTh : carry (T U L) (L - (i + 1)) = 1) :
    carry (R U L) (L - (i + 1)) = 0 := by
  have uh : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 := row_high U L (i + 1) hU (by omega)
    rw [hUh] at he
    exact he.symm
  have th : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [hTh] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ul0, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tl1] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have zero := six_tail_reflected_zero (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) upper
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) uh th emitT emitR
  have hr : carry (R U L) (L - (i + 1)) =
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
    row_high (R U L) L (i + 1) hR (by omega)
  exact hr.trans zero

theorem same_two_base_three_six_port
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2) (hMatch : Matched A V i 3) (hU6 : U (i + 1) = 6) :
    carry P (i + 1) = 0 ∧
    ((P (i + 1) = 4 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 1) ∨
      (P (i + 1) = 13 ∧ carry P (W - (i + 1)) = 1 ∧ A (i + 1) = 9 ∧
        carry A (i + 2) = 0 ∧ carry A (V - (i + 2)) = 1)) := by
  have pl0 : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl0, hU6] at ep
  have pSmall : 2 + carry P (W - (i + 1)) < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at ep
  have pPorts := two_six_incoming (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) (by omega)) pbit
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega)
  have transfer := same_matched_ancestor_transfer A P V i 3 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have ports := base_three_four_thirteen_ports (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    backA transfer (by omega)
  refine ⟨pl0, ?_⟩
  rcases ports with ⟨p4, balance, matched⟩ | ⟨p13, a9, low0, delta1⟩
  · exact Or.inl ⟨p4, by omega, balance, matched⟩
  · exact Or.inr ⟨p13, by omega, a9, low0, delta1⟩

theorem same_twelve_matched_excludes_six_and_fifteen
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hA0 : A 0 ≤ 9) (hPi : P i = 2) (hMatch : Matched A V i 3)
    (hRun : StateFrame U L i 12 4 9 0 0 0 0 1 1) :
    (TwelveNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    Q U L (i + 1) ≠ 15 ∧ Q U L (i + 1) ≠ 16 ∧
    (Q U L (i + 1) ≠ 9 → Q U L (i + 1) = 14 ∧ U (i + 1) = 8 ∧
      P (i + 1) = 6 ∧ Matched A V (i + 1) 3 ∧
      carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0)) ∧ U (i + 1) ≠ 6 := by
  have prior := same_twelve_matched_excludes_fifteen A P U V W L i hA hP hU hT hR hQ hB
    hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hMatch hRun
  refine ⟨prior, ?_⟩
  intro u6
  have room := matched_terminal_room A V i 3 hi hA0 hGrowA hMatch
  have rows := prior.1
  have digits : T U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
    rcases rows with h | h | h | h | h | h <;> omega
  obtain ⟨_pl0, ports⟩ := same_two_base_three_six_port A P U V W i hA hP hWV room
    hGrowA hGrowP hAP hPU hPi hMatch u6
  have pValues : P (i + 1) = 4 ∨ P (i + 1) = 13 := by
    rcases ports with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have roomNext : i + 2 < V := by
    rcases ports with ⟨_, _, matched⟩ | ⟨_, _, _, low0, _⟩
    · have nextRoomProof := matched_terminal_room A V (i + 1) 1 room hA0 hGrowA matched
      omega
    · have notLast : i + 2 ≠ V := by
        intro edge
        have bad : carry A V = 0 := by simpa only [edge] using low0
        omega
      omega
  obtain ⟨ui, ti, _ri, uli, tli, _rli, _uh, _th, _rh, _frame⟩ := hRun
  have ul1 : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tl0 : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have ulNext : carry U (i + 2) = 0 := by
    have h := row_low U (i + 1)
    rw [u6, ul1] at h
    exact h
  have tlNext : carry (T U L) (i + 2) = 1 := by
    have h := row_low (T U L) (i + 1)
    rw [digits.1, tl0] at h
    exact h
  have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have ep := row_grow P W (i + 1) hP (by omega) hGrowP
  change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
      (P (i + 1) + carry P (W - (i + 2))) % 10 at ep
  rw [hPU (i + 2) (by omega)] at ep
  have upper : U (i + 2) ≤ 14 := by
    have hm := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (show 0 < 10 by decide)
    rcases pValues with p4 | p13 <;> omega
  have zero : carry (R U L) (L - (i + 2)) = 0 := by
    simpa only [Nat.add_assoc] using same_reflected_r_zero_from_upper_sixteen U L (i + 1)
      hU hT hR (by omega) hU0 hT0 (by simpa only [Nat.add_assoc] using Nat.le_trans upper (show 14 ≤ 16 by decide))
      ulNext tlNext digits.2.1 digits.2.2.1
  omega

#print axioms same_reflected_r_zero_from_upper_sixteen
#print axioms same_two_base_three_six_port
#print axioms same_twelve_matched_excludes_six_and_fifteen
end P196.Research.TwelveSixPortExclusion
