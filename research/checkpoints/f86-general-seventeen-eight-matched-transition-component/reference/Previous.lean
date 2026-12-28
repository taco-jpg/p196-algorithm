import ZeroLowFourteenTransition
import FrameHighExitNext

namespace P196.Research.SixteenNineMatchedExitRestriction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ActualAncestorPhaseClosure P196.Research.FrameHighExitNext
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

def SixteenExitNextRows (u t r q a b c : Nat) : Prop :=
  (u = 16 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 17 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0)

private theorem sixteen_exit_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    SixteenExitNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [SixteenExitNextRows]

theorem same_next_carries_110_reflected_111_rows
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
    (ulNext : carry U (i + 1) = 1)
    (tlNext : carry (T U L) (i + 1) = 1)
    (rlNext : carry (R U L) (i + 1) = 0)
    (uhNext : carry U (L - (i + 1)) = 1)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    SixteenExitNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
    (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB hi hQ1 hB0 hC0 hsmall qFrame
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
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [rhNext] at he
    exact he.symm
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := sixteen_exit_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) hi)
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

private theorem large_digit_emission_lower (u a : Nat)
    (hlo : 15 ≤ u) (hhi : u ≤ 18) (ha : a ≤ 1) :
    11 ≤ (u + 1) % 10 + (u + a) % 10 := by
  have uc : u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> decide

theorem same_sixteen_nine_matched_two_exit_restriction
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 9) (hPl : carry P i = 0)
    (hPh : carry P (W - i) = 0) (hMatch : Matched A V i 2)
    (hRun : StateFrame U L i 16 14 9 1 0 0 1 1 1) :
    (SixteenExitNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    (Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 16) ∧
    carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 0 ∧
    P (i + 1) + 9 = U (i + 1) ∧
    ((StateFrame U L (i + 1) 16 14 9 1 1 0 1 0 1 ∧
      P (i + 1) = 7 ∧ Matched A V (i + 1) 5) ∨
     (StateFrame U L (i + 1) 17 16 14 1 1 0 1 1 1 ∧
      P (i + 1) = 8 ∧ Matched A V (i + 1) 6) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 18 ∧
      Q U L (i + 1) = 16 ∧
      carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
      carry (R U L) (L - (i + 2)) = 0 ∧
      P (i + 1) = 9 ∧ Matched A V (i + 1) 7 ∧
      Q U L (i + 2) ≠ 1 ∧ Q U L (i + 2) ≠ 6 ∧
      Q U L (i + 2) ≠ 10 ∧ Q U L (i + 2) ≠ 15)) := by
  have room := matched_terminal_room A V i 2 hi hA0 hGrowA hMatch
  obtain ⟨ui,ti,ri,uli,tli,rli,uh,th,rh,qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i,ui,uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i,ti,tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i,ri,rli]
  have rows := same_next_carries_110_reflected_111_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have lowP : carry P (i + 1) = 0 := by rw [row_low P i,hPi,hPl]
  have backP : carry P (W - (i + 1)) = 0 := by
    have he := row_high P W i hP (by omega)
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    rw [hPi,hPh] at he
    omega
  have smallP : P (i + 1) ≤ 9 := by
    have he := row_high P W (i + 1) hP (by omega)
    rw [backP] at he
    omega
  have emit : P (i + 1) + 9 = U (i + 1) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hPi,lowP,backP] at he
    simp only [Nat.add_zero,Nat.reduceMod] at he
    rw [Nat.mod_eq_of_lt (by omega : P (i + 1) < 10)] at he
    exact he.symm
  have lowerP : 7 ≤ P (i + 1) := by
    rcases rows.1 with h | h | h | h | h <;> omega
  have step := same_matched_ancestor_phase_step A P V i 2 hA room hGrowA hAP (by decide) hMatch
  have normal : ∃ nextBase, nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧
      P (i + 1) = 2 + nextBase := by
    rcases step.2 with normal | ⟨_lower,relation⟩ | ⟨_upper,relation⟩
    · exact normal
    · omega
    · omega
  obtain ⟨nextBase,_baseBound,nextMatch,relation⟩ := normal
  have noZeroBackT : U (i + 1) = 18 → T U L (i + 1) = 18 →
      carry (T U L) (L - (i + 2)) = 0 → False := by
    intro u18 t18 tBack0
    have pNext9 : P (i + 1) = 9 := by omega
    have base7 : nextBase = 7 := by omega
    have matched7 : Matched A V (i + 1) 7 := by simpa only [base7] using nextMatch
    have room2 := matched_terminal_room A V (i + 1) 7 room hA0 hGrowA matched7
    have backP2 : carry P (W - (i + 2)) = 0 := by
      have he : carry P (W - (i + 1)) =
          (P (i + 1) + carry P (W - (i + 2))) / 10 :=
        row_high P W (i + 1) hP (by omega)
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      rw [pNext9,backP] at he
      omega
    have pAfterBound : P (i + 2) ≤ 9 := by
      have he := row_high P W (i + 2) hP (by omega)
      rw [backP2] at he
      omega
    have step2 := same_matched_ancestor_phase_step A P V (i + 1) 7 hA (by omega)
      hGrowA hAP (by decide) matched7
    have pAfterLower : 6 ≤ P (i + 2) := by
      rcases step2.2 with ⟨lastBase,_lastBound,_lastMatch,rel⟩ | ⟨_lower,rel⟩ | ⟨_upper,rel⟩
      · change P (i + 2) = 7 + lastBase at rel
        omega
      · change P (i + 2) + 1 = 7 at rel
        omega
      · change P (i + 2) = 7 + 10 at rel
        omega
    have pLow2 : carry P (i + 2) = 0 := by
      have he := row_low P (i + 1)
      rw [pNext9,lowP] at he
      exact he
    have uAfterLower : 15 ≤ U (i + 2) := by
      have he := row_grow P W (i + 1) hP (by omega) hGrowP
      change nextColumns P W (i + 2) =
        (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega),pNext9,pLow2,backP2] at he
      simp only [Nat.add_zero,Nat.reduceMod] at he
      rw [Nat.mod_eq_of_lt (by omega : P (i + 2) < 10)] at he
      omega
    have lowU2 : carry U (i + 2) = 1 := by
      have he := row_low U (i + 1)
      rw [u18,ulNext] at he
      exact he
    have tAfterLower : 11 ≤ T U L (i + 2) := by
      have he := row_ng U L (i + 2) hU (by omega) hU0
      change T U L (i + 2) = (U (i + 2) + carry U (i + 2)) % 10 +
        (U (i + 2) + carry U (L - (i + 3))) % 10 at he
      rw [lowU2] at he
      have lower := large_digit_emission_lower (U (i + 2)) (carry U (L - (i + 3)))
        uAfterLower (hU.2.2.1 (i + 2) (by omega))
        (row_bit U L (L - (i + 3)) hU (Nat.sub_le _ _))
      omega
    have tAfterUpper := row_high (T U L) L (i + 2) hT (by omega)
    rw [tBack0] at tAfterUpper
    omega
  have qCases : Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 16 := by
    rcases rows.1 with h | h | h | h | h
    · exact Or.inl h.2.2.2.1
    · exact Or.inl h.2.2.2.1
    · exact False.elim (noZeroBackT h.1 h.2.1 h.2.2.2.2.2.1)
    · exact False.elim (noZeroBackT h.1 h.2.1 h.2.2.2.2.2.1)
    · exact Or.inr h.2.2.2.1
  refine ⟨rows,qCases,lowP,backP,emit,?_⟩
  rcases rows.1 with h | h | h | h | h
  · obtain ⟨u,t,r,q,a,b,c⟩ := h
    have eq : nextBase = 5 := by omega
    have matched5 : Matched A V (i + 1) 5 := by simpa only [eq] using nextMatch
    exact Or.inl ⟨⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩,by omega,matched5⟩
  · obtain ⟨u,t,r,q,a,b,c⟩ := h
    have eq : nextBase = 6 := by omega
    have matched6 : Matched A V (i + 1) 6 := by simpa only [eq] using nextMatch
    exact Or.inr (Or.inl ⟨⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩,by omega,matched6⟩)
  · exact False.elim (noZeroBackT h.1 h.2.1 h.2.2.2.2.2.1)
  · exact False.elim (noZeroBackT h.1 h.2.1 h.2.2.2.2.2.1)
  · obtain ⟨u,t,r,q,a,b,c⟩ := h
    have eq : nextBase = 7 := by omega
    have matched7 : Matched A V (i + 1) 7 := by simpa only [eq] using nextMatch
    have restriction := frame_high_exit_next_restrictions (Q U L) L i hQ hB (by omega)
      hQ1 hB0 hC0 hsmall qFrame
    have nextBad : Q U L (i + 2) ≠ 1 ∧ Q U L (i + 2) ≠ 6 ∧
        Q U L (i + 2) ≠ 10 ∧ Q U L (i + 2) ≠ 15 := by
      simpa [HighExitBad,q] using restriction
    exact Or.inr (Or.inr ⟨u,t,r,q,a,b,c,by omega,matched7,nextBad⟩)

#print axioms same_next_carries_110_reflected_111_rows
#print axioms same_sixteen_nine_matched_two_exit_restriction
end P196.Research.SixteenNineMatchedExitRestriction
