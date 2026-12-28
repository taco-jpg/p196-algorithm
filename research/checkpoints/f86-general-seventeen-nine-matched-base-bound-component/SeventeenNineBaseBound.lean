import ZeroLowNinePhase
import ActualAncestorPhaseClosure

namespace P196.Research.SeventeenNineBaseBound
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ZeroLowFourReturn P196.Research.ZeroLowNinePhase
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

def SeventeenNextRows (u t r q a b c : Nat) : Prop :=
  (u = 6 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 7 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ t = 18 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ t = 18 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 8 ∧ t = 18 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0)

private theorem seventeen_next_rows_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 0) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    SeventeenNextRows u t r q a b c := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨
      u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [SeventeenNextRows]

theorem same_next_carries_110_reflected_011_rows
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
    (uhNext : carry U (L - (i + 1)) = 0)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    SeventeenNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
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
  have emitT : T U L (i + 1) = (U (i + 1) + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = (T U L (i + 1) + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := seventeen_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

theorem same_seventeen_nine_requires_large_matched_base
    (A P U : Nat → Nat) (V W L i base : Nat)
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
    (hPh : carry P (W - i) = 1) (hBase : base ≤ 9) (hMatch : Matched A V i base)
    (hRun : StateFrame U L i 17 14 9 0 0 0 0 1 1) :
    (SeventeenNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    carry P (i + 1) = 0 ∧ P (i + 1) = U (i + 1) + 10 ∧ 16 ≤ P (i + 1) ∧
    6 ≤ base ∧ AncestorPhase A V (i + 1) ∧
    (base = 9 → Matched A V (i + 1) (U (i + 1) + 1)) := by
  have room := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  obtain ⟨ui,ti,ri,uli,tli,rli,uh,th,rh,qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i,ui,uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i,ti,tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i,ri,rli]
  have rows := same_next_carries_110_reflected_011_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have values : U (i + 1) = 6 ∨ U (i + 1) = 7 ∨ U (i + 1) = 8 := by
    rcases rows.1 with h | h | h | h | h <;> omega
  have plNext : carry P (i + 1) = 0 := by rw [row_low P i,hPi,hPl]
  have phNext : carry P (W - (i + 1)) = 1 := by
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have he := row_high P W i hP (by omega)
    rw [hPi,hPh] at he
    omega
  have ep := row_grow P W i hP (by omega) hGrowP
  rw [hPU (i + 1) (by omega),hPi,plNext,phNext] at ep
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at ep
  have backP : 1 = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    have he : carry P (W - (i + 1)) =
        (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
    rw [phNext] at he
    exact he
  have pBound := hP.2.2.1 (i + 1) (by omega)
  have pAfter := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
  have no9 : P (i + 1) ≠ 9 := by
    intro p9
    rw [p9] at ep
    rcases values with h | h | h <;> omega
  have pDiv : P (i + 1) / 10 = 1 := by omega
  have division := Nat.mod_add_div (P (i + 1)) 10
  rw [pDiv] at division
  have shift : P (i + 1) = U (i + 1) + 10 := by omega
  have p16 : 16 ≤ P (i + 1) := by rcases values with h | h | h <;> omega
  have step := same_matched_ancestor_phase_step A P V i base hA room hGrowA hAP hBase hMatch
  have upper : P (i + 1) ≤ base + 10 := by
    rcases step.2 with ⟨nextBase,bound,_matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩ <;> omega
  have baseLower : 6 ≤ base := by omega
  have phase := same_ancestor_phase_successor A P V i hA room hGrowA hAP (Or.inl ⟨base,hBase,hMatch⟩)
  refine ⟨rows,plNext,shift,p16,baseLower,phase,?_⟩
  intro b9
  rcases step.2 with ⟨nextBase,_bound,matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
  · have eq : nextBase = U (i + 1) + 1 := by omega
    rw [eq] at matched
    exact matched
  · omega
  · omega

theorem same_zero_low_nine_seven_large_base_excludes_seventeen
    (A P U : Nat → Nat) (V W L i base : Nat)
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hBaseLower : 4 ≤ base) (hBase : base ≤ 9)
    (hMatch : Matched A V i base) (hRun : StateFrame U L i 9 9 9 0 0 0 1 1 1) :
    U (i + 1) ≠ 17 := by
  have room := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  have next := same_zero_low_nine_four_predecessor_phase P U W L i hP hU hT hR hQ hB hLW
    (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall (Or.inr (Or.inl hPi)) hRun
  intro u17
  have pNine : P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 1 := by
    rcases next.2.1 with h9 | h9 | h14 | h17
    · omega
    · omega
    · omega
    · exact ⟨h17.2.2.1,h17.2.2.2⟩
  have plNext : carry P (i + 1) = 0 := next.2.2.1 (Or.inr hPi)
  have state : StateFrame U L (i + 1) 17 14 9 0 0 0 0 1 1 := by
    rcases next.2.2.2.2 with h9 | h14 | h17
    · have u9 := h9.1; omega
    · have u14 := h14.1; omega
    · exact h17
  have step := same_matched_ancestor_phase_step A P V i base hA room hGrowA hAP hBase hMatch
  rcases step.2 with ⟨nextBase,bound,matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
  · have smallBase : nextBase ≤ 5 := by omega
    obtain ⟨_rows,_low,_shift,_p16,required,_phase,_nine⟩ :=
      same_seventeen_nine_requires_large_matched_base A P U V W L (i + 1) nextBase
        hA hP hU hT hR hQ hB hWV hLW room hGrowA hGrowP hAP hPU
        hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 pNine.1 plNext pNine.2 bound matched state
    omega
  · omega
  · omega

#print axioms same_next_carries_110_reflected_011_rows
#print axioms same_seventeen_nine_requires_large_matched_base
#print axioms same_zero_low_nine_seven_large_base_excludes_seventeen
end P196.Research.SeventeenNineBaseBound
