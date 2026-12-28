import PostThirteenReentry
import UniformNinePhaseTransitions

namespace P196.Research.OneReentryNine
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformNinePhaseTransitions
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


private theorem one_reentry_scalar (u t r q a b c : Nat)
    (hu : u ≤ 11) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 0)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0 := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

private theorem one_six_normal_port (base a beta delta p : Nat)
    (hBase : base = 1 ∨ base = 6) (ha : a ≤ 18) (hd : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hP : p = 7 ∨ p = 16) (hBalance : a + base = p + 9 * beta) :
    p = 7 ∧ a = (7 - base) + 9 * beta := by
  have bb : beta ≤ 1 := by omega
  rcases hBase with b1 | b6 <;> rcases hP with p7 | p16
  · exact ⟨p7, by omega⟩
  · omega
  · exact ⟨p7, by omega⟩
  · omega

theorem same_one_reentry_returns_nine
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
    (hPi : P i = 11) (hRun : StateFrame U L i 1 4 9 1 0 1 1 1 0) :
    StateFrame U L (i + 1) 9 9 9 0 0 1 1 1 0 ∧ carry P (i + 1) = 1 := by
  have pl1 : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega), hPi, pl1] at ep
  have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
  rw [hm] at ep
  have upper : U (i + 1) ≤ 11 := by
    have pm := Nat.mod_lt (P (i + 1) + 1) (show 0 < 10 by decide)
    omega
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
  obtain ⟨u9, t9, r9, q9, uh1, th1, rh0⟩ := one_reentry_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) upper
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ
  exact ⟨⟨u9, t9, r9, ulNext, tlNext, rlNext, uh1, th1, rh0, future.2 q9⟩, pl1⟩

theorem same_one_reentry_matched_ancestor_ports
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
    (hPi : P i = 11) (hRun : StateFrame U L i 1 4 9 1 0 1 1 1 0)
    (hBase : base = 1 ∨ base = 6) (hMatched : Matched A V i base) :
    StateFrame U L (i + 1) 9 9 9 0 0 1 1 1 0 ∧ carry P (i + 1) = 1 ∧
    ((P (i + 1) = 7 ∧ Matched A V (i + 1) (7 - base)) ∨
      (base = 6 ∧ P (i + 1) = 16 ∧ A (i + 1) = 9 ∧
        carry A (i + 2) = 0 ∧ carry A (V - (i + 2)) = 1)) := by
  have state := same_one_reentry_returns_nine P U W L i hP hU hT hR hQ hB hLW (by omega)
    hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have ports := same_eleven_nine_ancestor_port A P U V W i base hA hP hWV hi hGrowA hGrowP
    hAP hPU (by omega) hMatched.1 hMatched.2 hPi state.1.1
  have pValues : P (i + 1) = 7 ∨ P (i + 1) = 16 := by
    rcases ports.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  refine ⟨state.1, state.2, ?_⟩
  rcases ports.2 with normal | lowerMismatch | upperMismatch
  · have backA : carry A (V - (i + 1)) =
        (A (i + 1) + carry A (V - (i + 2))) / 10 := by
      simpa only [Nat.add_assoc] using row_high A V (i + 1) hA hi
    obtain ⟨p7, aEq⟩ := one_six_normal_port base (A (i + 1))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) hBase
      (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
      backA pValues normal.2
    exact Or.inl ⟨p7, aEq, normal.1⟩
  · have b8 := lowerMismatch.1
    omega
  · obtain ⟨b6, a9, p16, _alpha0, _beta1, delta1, low0⟩ := upperMismatch
    exact Or.inr ⟨b6, p16, a9, low0, delta1⟩

#print axioms same_one_reentry_returns_nine
#print axioms same_one_reentry_matched_ancestor_ports
end P196.Research.OneReentryNine
