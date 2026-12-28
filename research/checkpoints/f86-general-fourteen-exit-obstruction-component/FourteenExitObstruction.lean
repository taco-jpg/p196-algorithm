import FourReentryNoExit

namespace P196.Research.FourteenExitObstruction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineTwoTransition
open P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit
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

private theorem matched_base_two_nonzero_port
    (base a low alpha beta delta p : Nat)
    (hb : 2 ≤ base) (ha : a ≤ 18) (hd : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p) : p ≠ 0 := by
  intro p0
  have bb : beta ≤ 1 := by omega
  rcases hTransfer with normal | leftWrap | rightWrap
  · have balance := normal.1
    omega
  · have balance := leftWrap.2.2.2.2.2
    omega
  · have balance := rightWrap.2.2.2.2.2
    omega

theorem same_matched_two_predecessor_three_lower
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hb : 2 ≤ base) (hBase : base ≤ 8)
    (hMatch : Matched A V i base) (hPi : P i = 2) : 3 ≤ U (i + 1) := by
  have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP hBase hMatch
  have backA := row_high A V (i + 1) hA hi
  have nonzero := matched_base_two_nonzero_port base (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    hb (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    backA transfer
  have lowP : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have backP := row_high P W (i + 1) hP (by omega)
  have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have he := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, lowP, Nat.add_zero] at he
  have small : 2 + carry P (W - (i + 1)) < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at he
  have bad : U (i + 1) ≤ 2 → False := by
    intro hu
    have k0 : carry P (W - (i + 1)) = 0 := by omega
    have pSmall : P (i + 1) < 10 := by omega
    simp only [Nat.add_zero, Nat.mod_eq_of_lt pSmall] at he
    exact nonzero (by omega)
  omega

def LowFourExitRow (U : Nat → Nat) (L i : Nat) : Prop :=
  U i = 4 ∧ T U L i = 8 ∧ carry U i = 0 ∧ carry (T U L) i = 1 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 0

private theorem three_zero_backs_upper (x y z a b c : Nat)
    (hx : (x + a) / 10 = 0) (hy : (y + b) / 10 = 0)
    (hz : (z + c) / 10 = 0)
    (ey : y = x % 10 + (x + a) % 10)
    (ez : z = y % 10 + (y + b) % 10) : x ≤ 2 := by
  have xa : x + a < 10 := by omega
  have xs : x < 10 := by omega
  have yb : y + b < 10 := by omega
  have ys : y < 10 := by omega
  rw [Nat.mod_eq_of_lt xs, Nat.mod_eq_of_lt xa] at ey
  rw [Nat.mod_eq_of_lt ys, Nat.mod_eq_of_lt yb] at ez
  omega

theorem same_matched_two_low_four_exit_impossible
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hb : 2 ≤ base) (hBase : base ≤ 8)
    (hMatch : Matched A V i base) (hPi : P i = 2)
    (hRow : LowFourExitRow U L i) : False := by
  have lower := same_matched_two_predecessor_three_lower A P U V W i base
    hA hP hWV hi hGrowA hGrowP hAP hPU hb hBase hMatch hPi
  obtain ⟨ui, ti, uli, tli, uh0, th0, rh0⟩ := hRow
  have ul : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tl : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have eu := row_high U L (i + 1) hU (by omega)
  have et := row_high (T U L) L (i + 1) hT (by omega)
  have er := row_high (R U L) L (i + 1) hR (by omega)
  rw [uh0] at eu
  rw [th0] at et
  rw [rh0] at er
  have emitT := row_ng U L (i + 1) hU (by omega) hU0
  have emitR := row_ng (T U L) L (i + 1) hT (by omega) hT0
  rw [ul, Nat.add_zero] at emitT
  rw [tl, Nat.add_zero] at emitR
  have upper := three_zero_backs_upper (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    eu.symm et.symm er.symm emitT emitR
  omega

private theorem zero_base_four_port (a low alpha beta delta p : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 0 a low alpha beta delta p)
    (hValues : p = 2 ∨ p = 11) : p = 2 ∧ a = 2 + 9 * beta ∧ low = beta := by
  have bb : beta ≤ 1 := by omega
  rcases hTransfer with normal | leftWrap | rightWrap
  · have p2 : p = 2 := by omega
    exact ⟨p2, by omega, normal.2⟩
  · have bad := leftWrap.2.2.2.2.2
    omega
  · have bad := rightWrap.2.2.2.2.2
    omega

theorem same_matched_zero_two_four_frame_excludes_fourteen
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 2 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hMatch : Matched A V i 0) (hPi : P i = 2) (hRun : FourFrame U L i) :
    Q U L (i + 1) ≠ 14 := by
  intro q14
  have rows := (same_four_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun).1
  have needed : U (i + 1) = 4 ∧ T U L (i + 1) = 8 ∧
      carry U (L - (i + 2)) = 0 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
      carry (R U L) (L - (i + 2)) = 0 := by
    rcases rows with h | h | h | h | h | h
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
    · exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
  have pValues := (same_two_or_eleven_next_bound P U W i hP (by omega) hGrowP hPU
    (Or.inl hPi)).2 needed.1
  have transfer := same_matched_ancestor_transfer A P V i 0 hA (by omega) hGrowA hAP
    (by decide) hMatch
  obtain ⟨p2, aEq, aLow⟩ := zero_base_four_port (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    (hA.2.2.1 (i + 1) (by omega)) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    (row_high A V (i + 1) hA (by omega)) transfer pValues
  have aMatched : Matched A V (i + 1) 2 := ⟨aEq, aLow⟩
  obtain ⟨ui, ti, _ri, uli, tli, _rli, _uh, _th, _rh, _future⟩ := hRun
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rowNext : LowFourExitRow U L (i + 1) :=
    ⟨needed.1, needed.2.1, ulNext, tlNext, needed.2.2.1, needed.2.2.2.1, needed.2.2.2.2⟩
  exact same_matched_two_low_four_exit_impossible A P U V W L (i + 1) 2 hA hP hU hT hR
    hWV hLW (by omega) hGrowA hGrowP hAP hPU hU0 hT0 (by decide) (by decide) aMatched p2 rowNext

#print axioms same_matched_two_predecessor_three_lower
#print axioms same_matched_two_low_four_exit_impossible
#print axioms same_matched_zero_two_four_frame_excludes_fourteen
end P196.Research.FourteenExitObstruction
