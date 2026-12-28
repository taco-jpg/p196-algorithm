import ActualAncestorPhaseClosure
import ZeroLowNinePhase

namespace P196.Research.ZeroLowFourteenTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ActualAncestorPhaseClosure P196.Research.ZeroLowNinePhase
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

def ZeroFourteenNextRows (u t r q a b c : Nat) : Prop :=
  (u = 14 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 16 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 18 ∧ t = 17 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 1 ∧ c = 1)

private theorem zero_fourteen_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    ZeroFourteenNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [ZeroFourteenNextRows]

theorem same_next_carries_100_reflected_111_rows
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
    (tlNext : carry (T U L) (i + 1) = 0)
    (rlNext : carry (R U L) (i + 1) = 0)
    (uhNext : carry U (L - (i + 1)) = 1)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    ZeroFourteenNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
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
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := zero_fourteen_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) hi)
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

private theorem fourteen_incoming_scalar (p0 p low k n u : Nat)
    (hp0 : p0 = 7 ∨ p0 = 16) (hp : p ≤ 17) (hlow : low ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10)
    (he : u = (p + (p0 + low) / 10) % 10 + (p0 + k) % 10)
    (hValues : u = 14 ∨ u = 16) :
    (u = 14 ∧ ((p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1))) ∨
    (u = 16 ∧ p0 = 7 ∧ p = 9 ∧ k = 0) := by
  have pc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
      p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 := by omega
  have lc : low = 0 ∨ low = 1 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases hp0 with rfl | rfl <;>
    rcases pc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases lc with rfl | rfl <;> rcases nc with rfl | rfl <;>
    subst k u <;> simp_all

theorem same_zero_low_fourteen_matched_seven_transition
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7 ∨ P i = 16) (hMatch : Matched A V i 7)
    (hRun : StateFrame U L i 14 9 9 0 0 0 1 1 1) :
    (ZeroFourteenNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    Q U L (i + 1) = 9 ∧
    (P i = 7 → carry P (i + 1) = 0) ∧ (P i = 16 → carry P (i + 1) = 1) ∧
    ((StateFrame U L (i + 1) 14 9 9 1 0 0 0 1 1 ∧
      ((P (i + 1) = 7 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 0) ∨
       (P (i + 1) = 16 ∧ carry P (W - (i + 1)) = 1 ∧ Matched A V (i + 1) 9))) ∨
     (P i = 7 ∧ StateFrame U L (i + 1) 16 14 9 1 0 0 1 1 1 ∧
      P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 0 ∧ Matched A V (i + 1) 2)) := by
  have room := matched_terminal_room A V i 7 hi hA0 hGrowA hMatch
  obtain ⟨ui,ti,ri,uli,tli,rli,uh,th,rh,qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i,ui,uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i,ti,tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i,ri,rli]
  have rows := same_next_carries_100_reflected_111_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have upper : U (i + 1) ≤ 17 := by
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega)] at he
    have hm := Nat.mod_lt (P (i + 1) + carry P (i + 1)) (show 0 < 10 by decide)
    rcases hPi with p7 | p16
    · rw [p7] at he; omega
    · rw [p16] at he; omega
  have values : U (i + 1) = 14 ∨ U (i + 1) = 16 := by
    rcases rows.1 with h | h | h | h | h <;> omega
  have qNine : Q U L (i + 1) = 9 := by
    rcases rows.1 with h | h | h | h | h <;> omega
  have step := same_matched_ancestor_phase_step A P V i 7 hA room hGrowA hAP (by decide) hMatch
  have pBound : P (i + 1) ≤ 17 := by
    rcases step.2 with ⟨lastBase,lastBound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),row_low P i] at ep
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have ports := fourteen_incoming_scalar (P i) (P (i + 1)) (carry P i)
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) hPi pBound
    (row_bit P W i hP (by omega)) (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP ep values
  have normal : ∃ lastBase, lastBase ≤ 9 ∧ Matched A V (i + 1) lastBase ∧ P (i + 1) = 7 + lastBase := by
    rcases step.2 with normal | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
    · exact normal
    · rcases ports with ⟨_u,ps⟩ | h
      · rcases ps with h | h <;> omega
      · omega
    · rcases ports with ⟨_u,ps⟩ | h
      · rcases ps with h | h <;> omega
      · omega
  obtain ⟨lastBase,_lastBound,matched,sum⟩ := normal
  have pLow := row_low P i
  have lowBit := row_bit P W i hP (by omega)
  refine ⟨rows,qNine,?_,?_,?_⟩
  · intro p7; rw [p7] at pLow; omega
  · intro p16; rw [p16] at pLow; omega
  · rcases ports with ⟨u14,ps⟩ | ⟨u16,p7,p9,k0⟩
    · have state : StateFrame U L (i + 1) 14 9 9 1 0 0 0 1 1 := by
        rcases rows.1 with h14 | h16 | h18 | h18 | h18
        · obtain ⟨u,t,r,q,a,b,c⟩ := h14
          exact ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩
        · omega
        · omega
        · omega
        · omega
      refine Or.inl ⟨state,?_⟩
      rcases ps with ⟨p7,k0⟩ | ⟨p16,k1⟩
      · have eq : lastBase = 0 := by omega
        rw [eq] at matched
        exact Or.inl ⟨p7,k0,matched⟩
      · have eq : lastBase = 9 := by omega
        rw [eq] at matched
        exact Or.inr ⟨p16,k1,matched⟩
    · have state : StateFrame U L (i + 1) 16 14 9 1 0 0 1 1 1 := by
        rcases rows.1 with h14 | h16 | h18 | h18 | h18
        · omega
        · obtain ⟨u,t,r,q,a,b,c⟩ := h16
          exact ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩
        · omega
        · omega
        · omega
      have eq : lastBase = 2 := by omega
      rw [eq] at matched
      exact Or.inr ⟨p7,state,p9,k0,matched⟩

theorem same_zero_low_nine_enters_matched_fourteen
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
    (hA0 : A 0 ≤ 9)
    (hOrigin : (P i = 7 ∧ Matched A V i 0) ∨ (P i = 16 ∧ Matched A V i 9))
    (hRun : StateFrame U L i 9 9 9 0 0 0 1 1 1) :
    U (i + 1) = 14 →
    StateFrame U L (i + 1) 14 9 9 0 0 0 1 1 1 ∧
    P (i + 1) = P i ∧ Matched A V (i + 1) 7 ∧
    (P i = 7 → carry P (i + 1) = 0) ∧ (P i = 16 → carry P (i + 1) = 1) := by
  have origin : ∃ base, base ≤ 9 ∧ Matched A V i base ∧
      ((P i = 7 ∧ base = 0) ∨ (P i = 16 ∧ base = 9)) := by
    rcases hOrigin with ⟨p7,matched⟩ | ⟨p16,matched⟩
    · exact ⟨0,by decide,matched,Or.inl ⟨p7,rfl⟩⟩
    · exact ⟨9,by decide,matched,Or.inr ⟨p16,rfl⟩⟩
  obtain ⟨base,bounded,matched,origin⟩ := origin
  have room := matched_terminal_room A V i base hi hA0 hGrowA matched
  have pCases : P i = 2 ∨ P i = 7 ∨ P i = 11 ∨ P i = 16 := by
    rcases origin with h | h <;> omega
  have next := same_zero_low_nine_four_predecessor_phase P U W L i hP hU hT hR hQ hB hLW
    (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall pCases hRun
  intro u14
  have pNext : P (i + 1) = 7 ∨ P (i + 1) = 16 := by
    rcases next.2.1 with h9 | h9 | h14 | h17
    · omega
    · omega
    · rcases h14.2.2 with h | h <;> omega
    · omega
  have state : StateFrame U L (i + 1) 14 9 9 0 0 0 1 1 1 := by
    rcases next.2.2.2.2 with h9 | h14 | h17
    · have u9 := h9.1; omega
    · exact h14
    · have u17 := h17.1; omega
  have step := same_matched_ancestor_phase_step A P V i base hA room hGrowA hAP bounded matched
  have join : P (i + 1) = P i ∧ Matched A V (i + 1) 7 := by
    rcases step.2 with ⟨lastBase,lastBound,lastMatch,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
    · have eq : lastBase = 7 := by
        rcases origin with h | h <;> rcases pNext with h | h <;> omega
      rw [eq] at lastMatch
      exact ⟨by rcases origin with h | h <;> omega,lastMatch⟩
    · rcases origin with h | h <;> rcases pNext with h | h <;> omega
    · rcases origin with h | h <;> rcases pNext with h | h <;> omega
  exact ⟨state,join.1,join.2,(fun h => next.2.2.1 (Or.inr h)),
    (fun h => next.2.2.2.1 (Or.inr h))⟩

#print axioms same_next_carries_100_reflected_111_rows
#print axioms same_zero_low_fourteen_matched_seven_transition
#print axioms same_zero_low_nine_enters_matched_fourteen
end P196.Research.ZeroLowFourteenTransition
