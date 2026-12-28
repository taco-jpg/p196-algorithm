import ActualAncestorPhaseClosure

namespace P196.Research.LowFourMatchedTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ActualAncestorPhaseClosure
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

def LowFourNextRows (u t r q a b c : Nat) : Prop :=
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 7 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ t = 17 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 9 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 18 ∧ r = 17 ∧ q = 15 ∧ a = 0 ∧ b = 1 ∧ c = 1)

private theorem low_four_next_rows_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    LowFourNextRows u t r q a b c := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨
      u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [LowFourNextRows]

theorem same_next_carries_000_reflected_011_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (ulNext : carry U (i + 1) = 0)
    (tlNext : carry (T U L) (i + 1) = 0)
    (rlNext : carry (R U L) (i + 1) = 0)
    (uhNext : carry U (L - (i + 1)) = 0)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    LowFourNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB hi hQ1 hB0 hC0 hsmall qFrame
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by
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
  have rows := low_four_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

private theorem eleven_four_digits (p k n u : Nat)
    (hp : p ≤ 14) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10) (he : u = (p + 1) % 10 + 1 + k)
    (hValues : u = 4 ∨ u = 7 ∨ u = 8 ∨ u = 9) :
    (u = 4 ∧ ((p = 2 ∧ k = 0) ∨ (p = 11 ∧ k = 1))) ∨
    (u = 7 ∧ ((p = 5 ∧ k = 0) ∨ (p = 14 ∧ k = 1))) ∨
    (u = 8 ∧ p = 6 ∧ k = 0) ∨ (u = 9 ∧ p = 7 ∧ k = 0) := by
  have pc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases pc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases nc with rfl | rfl <;> subst k u <;> simp_all

def LowFourAncestorPorts (A P U : Nat → Nat) (V W i : Nat) : Prop :=
  (U (i + 1) = 4 ∧ P (i + 1) = 11 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 7) ∨
  (U (i + 1) = 7 ∧
    ((P (i + 1) = 5 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 1) ∨
     (P (i + 1) = 14 ∧ carry P (W - (i + 1)) = 1 ∧ UpperMismatch A V (i + 1)))) ∨
  (U (i + 1) = 8 ∧ P (i + 1) = 6 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 2) ∨
  (U (i + 1) = 9 ∧ P (i + 1) = 7 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 3)

theorem same_eleven_base_four_ports
    (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 11) (hMatch : Matched A V i 4)
    (hUValues : U (i + 1) = 4 ∨ U (i + 1) = 7 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9) :
    carry P (i + 1) = 1 ∧ LowFourAncestorPorts A P U V W i := by
  have plNext : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have step := same_matched_ancestor_phase_step A P V i 4 hA hi hGrowA hAP (by decide) hMatch
  have pBound : P (i + 1) ≤ 14 := by
    rcases step.2 with ⟨nextBase, bound, _matched, sum⟩ | ⟨_lower, sum⟩ | ⟨_upper, sum⟩ <;> omega
  have pbit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega), hPi, plNext] at ep
  have pmod : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
  rw [pmod] at ep
  have pPorts := eleven_four_digits (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (U (i + 1)) pBound
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP (by omega) hUValues
  refine ⟨plNext, ?_⟩
  rcases step.2 with ⟨nextBase, bound, matched, sum⟩ | ⟨_lower, sum⟩ | ⟨upper, sum⟩
  · rcases pPorts with ⟨u4, pk⟩ | ⟨u7, pk⟩ | ⟨u8, p6, k0⟩ | ⟨u9, p7, k0⟩
    · rcases pk with ⟨p2, _k0⟩ | ⟨p11, k1⟩
      · omega
      · have eq : nextBase = 7 := by omega
        rw [eq] at matched
        exact Or.inl ⟨u4, p11, k1, matched⟩
    · rcases pk with ⟨p5, k0⟩ | ⟨p14, _k1⟩
      · have eq : nextBase = 1 := by omega
        rw [eq] at matched
        exact Or.inr (Or.inl ⟨u7, Or.inl ⟨p5, k0, matched⟩⟩)
      · omega
    · have eq : nextBase = 2 := by omega
      rw [eq] at matched
      exact Or.inr (Or.inr (Or.inl ⟨u8, p6, k0, matched⟩))
    · have eq : nextBase = 3 := by omega
      rw [eq] at matched
      exact Or.inr (Or.inr (Or.inr ⟨u9, p7, k0, matched⟩))
  · rcases pPorts with h4 | h7 | h8 | h9
    · rcases h4.2 with h2 | h11 <;> omega
    · rcases h7.2 with h5 | h14 <;> omega
    · omega
    · omega
  · rcases pPorts with h4 | ⟨u7, pk⟩ | h8 | h9
    · rcases h4.2 with h2 | h11 <;> omega
    · rcases pk with ⟨p5, _k0⟩ | ⟨p14, k1⟩
      · omega
      · exact Or.inr (Or.inl ⟨u7, Or.inr ⟨p14, k1, upper⟩⟩)
    · omega
    · omega

theorem same_low_four_eleven_four_transition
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 11) (hMatch : Matched A V i 4)
    (hRun : StateFrame U L i 4 9 9 1 0 0 0 1 1) :
    (LowFourNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    carry P (i + 1) = 1 ∧ LowFourAncestorPorts A P U V W i ∧
    (Q U L (i + 1) = 9 →
      StateFrame U L (i + 1) 4 9 9 0 0 0 1 1 1 ∨
      StateFrame U L (i + 1) 7 14 9 0 0 0 0 1 1 ∨
      StateFrame U L (i + 1) 8 17 14 0 0 0 1 0 1) ∧
    (Q U L (i + 1) ≠ 9 →
      (Q U L (i + 1) = 14 ∨ Q U L (i + 1) = 15) ∧ U (i + 1) = 9 ∧
      P (i + 1) = 7 ∧ Matched A V (i + 1) 3) := by
  have room := matched_terminal_room A V i 4 hi hA0 hGrowA hMatch
  obtain ⟨ui, ti, ri, uli, tli, rli, uh, th, rh, qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have hNext := same_next_carries_000_reflected_011_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have values : U (i + 1) = 4 ∨ U (i + 1) = 7 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9 := by
    rcases hNext.1 with h | h | h | h | h <;> omega
  have ports := same_eleven_base_four_ports A P U V W i hA hP hWV room
    hGrowA hGrowP hAP hPU hPi hMatch values
  refine ⟨hNext, ports.1, ports.2, ?_, ?_⟩
  · intro q9
    have nextFrame := hNext.2.2.2.2 q9
    rcases hNext.1 with h4 | h7 | h8 | h14 | h15
    · obtain ⟨u,t,r,_q,a,b,c⟩ := h4
      exact Or.inl ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,nextFrame⟩
    · obtain ⟨u,t,r,_q,a,b,c⟩ := h7
      exact Or.inr (Or.inl ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,nextFrame⟩)
    · obtain ⟨u,t,r,_q,a,b,c⟩ := h8
      exact Or.inr (Or.inr ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,nextFrame⟩)
    · omega
    · omega
  · intro exit
    have digits : (Q U L (i + 1) = 14 ∨ Q U L (i + 1) = 15) ∧ U (i + 1) = 9 := by
      rcases hNext.1 with h4 | h7 | h8 | h14 | h15
      · omega
      · omega
      · omega
      · exact ⟨Or.inl h14.2.2.2.1,h14.1⟩
      · exact ⟨Or.inr h15.2.2.2.1,h15.1⟩
    rcases ports.2 with h4 | h7 | h8 | h9
    · omega
    · omega
    · omega
    · exact ⟨digits.1,digits.2,h9.2.1,h9.2.2.2⟩

#print axioms same_next_carries_000_reflected_011_rows
#print axioms same_eleven_base_four_ports
#print axioms same_low_four_eleven_four_transition
end P196.Research.LowFourMatchedTransition
