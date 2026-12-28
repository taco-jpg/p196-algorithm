import SixteenNineMatchedExitRestriction
namespace P196.Research.SeventeenEightMatchedTransition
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

def SeventeenEightNextRows (u t r q a b c : Nat) : Prop :=
  (u = 17 ∧ t = 16 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 18 ∧ t = 17 ∧ r = 16 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 18 ∧ t = 18 ∧ r = 17 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 1)

private theorem seventeen_eight_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 1)
    (hrh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    SeventeenEightNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [SeventeenEightNextRows]

private theorem eight_incoming_scalar (p k e u : Nat)
    (hp : p ≤ 16) (he : e ≤ 1) (hk : k = (p + e) / 10)
    (hu : u = p % 10 + (8 + k) % 10) (hValues : u = 17 ∨ u = 18) :
    p = 9 ∧ u = 17 + k ∧ k ≤ 1 := by
  have kb : k ≤ 1 := by omega
  have small : 8 + k < 10 := by omega
  rw [Nat.mod_eq_of_lt small] at hu
  have psmall : p < 10 := by
    by_cases h : p < 10
    · exact h
    · have div : p / 10 = 1 := by omega
      have balance := Nat.mod_add_div p 10
      rw [div] at balance
      omega
  rw [Nat.mod_eq_of_lt psmall] at hu
  omega

private theorem upper_nine_reflected_one_impossible (u t r a b c : Nat)
    (hu : u ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hrh : (r + c) / 10 = 1) : False := by
  have u9 : u = 9 := by omega
  have a1 : a = 1 := by omega
  rw [u9,a1] at ht
  have t0 : t = 0 := ht
  rw [t0] at hr
  have bc : b = 0 ∨ b = 1 := by omega
  rcases bc with rfl | rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] at hr <;> omega

theorem same_next_carries_111_reflected_111_rows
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
    (rlNext : carry (R U L) (i + 1) = 1)
    (uhNext : carry U (L - (i + 1)) = 1)
    (thNext : carry (T U L) (L - (i + 1)) = 1)
    (rhNext : carry (R U L) (L - (i + 1)) = 1)
    (qFrame : Frame (Q U L) L i) :
    SeventeenEightNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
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
  have emitQ : Q U L (i + 1) = (R U L (i + 1) + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := seventeen_eight_next_rows_scalar
    (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) hi)
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

theorem same_seventeen_eight_matched_six_transition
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hPl : carry P i = 0)
    (hMatch : Matched A V i 6)
    (hRun : StateFrame U L i 17 16 14 1 1 0 1 1 1) :
    (SeventeenEightNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ Matched A V (i + 1) 3 ∧
    Q U L (i + 1) ≠ 16 ∧
    ((StateFrame U L (i + 1) 17 16 14 1 1 1 1 1 0 ∧ carry P (W - (i + 1)) = 0) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 17 ∧ R U L (i + 1) = 16 ∧
      Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 17 ∧
      Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9)) := by
  have room := matched_terminal_room A V i 6 hi hA0 hGrowA hMatch
  obtain ⟨ui,ti,ri,uli,tli,rli,uh,th,rh,qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i,ui,uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i,ti,tli]
  have rlNext : carry (R U L) (i + 1) = 1 := by rw [row_low (R U L) i,ri,rli]
  have rows := same_next_carries_111_reflected_111_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have values : U (i + 1) = 17 ∨ U (i + 1) = 18 := by
    rcases rows.1 with h | h | h | h <;> omega
  have lowP : carry P (i + 1) = 0 := by rw [row_low P i,hPi,hPl]
  have step := same_matched_ancestor_phase_step A P V i 6 hA room hGrowA hAP (by decide) hMatch
  have pBound : P (i + 1) ≤ 16 := by
    rcases step.2 with ⟨base,bound,_matched,relation⟩ | ⟨_lower,relation⟩ | ⟨_upper,relation⟩ <;> omega
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have emit : U (i + 1) = P (i + 1) % 10 + (8 + carry P (W - (i + 1))) % 10 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega),hPi,lowP] at he
    simpa only [Nat.add_zero] using he
  obtain ⟨p9,affine,_bit⟩ := eight_incoming_scalar (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) pBound
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP emit values
  have matched3 : Matched A V (i + 1) 3 := by
    rcases step.2 with ⟨base,_bound,matched,relation⟩ | ⟨_lower,relation⟩ | ⟨_upper,relation⟩
    · have eq : base = 3 := by omega
      simpa only [eq] using matched
    · omega
    · omega
  have room2 := matched_terminal_room A V (i + 1) 3 room hA0 hGrowA matched3
  have uUpper : U (i + 1) = 18 → U (i + 2) ≤ 9 := by
    intro u18
    have back1 : carry P (W - (i + 1)) = 1 := by omega
    have far1 : carry P (W - (i + 2)) = 1 := by
      rw [p9,back1] at backP
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      omega
    have he := row_grow P W (i + 1) hP (by omega) hGrowP
    change nextColumns P W (i + 2) =
      (P (i + 2) + carry P (i + 2)) % 10 +
      (P (i + 1) + carry P (W - (i + 2))) % 10 at he
    rw [hPU (i + 2) (by omega),p9,far1] at he
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    have modBound := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (show 0 < 10 by decide)
    omega
  have noSixteen : Q U L (i + 1) ≠ 16 := by
    intro q16
    have row : U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows.1 with h | h | h | h
      · omega
      · omega
      · omega
      · exact ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩
    obtain ⟨u18,t18,uBack,rBack⟩ := row
    have ulAfter : carry U (i + 2) = 1 := by
      have he : carry U (i + 2) = (U (i + 1) + carry U (i + 1)) / 10 := row_low U (i + 1)
      rw [u18,ulNext] at he
      exact he
    have tlAfter : carry (T U L) (i + 2) = 1 := by
      have he : carry (T U L) (i + 2) = (T U L (i + 1) + carry (T U L) (i + 1)) / 10 := row_low (T U L) (i + 1)
      rw [t18,tlNext] at he
      exact he
    have eu : (U (i + 2) + carry U (L - (i + 3))) / 10 = 1 := by
      have he : carry U (L - (i + 2)) =
        (U (i + 2) + carry U (L - (i + 3))) / 10 := row_high U L (i + 2) hU (by omega)
      rw [uBack] at he
      exact he.symm
    have er : (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 = 1 := by
      have he : carry (R U L) (L - (i + 2)) =
        (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 := row_high (R U L) L (i + 2) hR (by omega)
      rw [rBack] at he
      exact he.symm
    have et : T U L (i + 2) = (U (i + 2) + 1) % 10 +
        (U (i + 2) + carry U (L - (i + 3))) % 10 := by
      simpa only [T,ulAfter,Nat.add_assoc] using row_ng U L (i + 2) hU (by omega) hU0
    have etr : R U L (i + 2) = (T U L (i + 2) + 1) % 10 +
        (T U L (i + 2) + carry (T U L) (L - (i + 3))) % 10 := by
      simpa only [R,tlAfter,Nat.add_assoc] using row_ng (T U L) L (i + 2) hT (by omega) hT0
    exact upper_nine_reflected_one_impossible (U (i + 2)) (T U L (i + 2)) (R U L (i + 2))
      (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) (carry (R U L) (L - (i + 3)))
      (uUpper u18) (row_bit U L (L - (i + 3)) hU (Nat.sub_le _ _))
      (row_bit (T U L) L (L - (i + 3)) hT (Nat.sub_le _ _))
      (row_bit (R U L) L (L - (i + 3)) hR (Nat.sub_le _ _)) eu et etr er
  refine ⟨rows,p9,lowP,matched3,noSixteen,?_⟩
  rcases rows.1 with h | h | h | h
  · obtain ⟨u,t,r,q,a,b,c⟩ := h
    exact Or.inl ⟨⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩,by omega⟩
  · obtain ⟨u,t,r,q,a,b,c⟩ := h
    exact Or.inr (Or.inl ⟨u,t,r,q,a,b,c,by omega,uUpper u⟩)
  · obtain ⟨u,t,r,q,a,b,c⟩ := h
    exact Or.inr (Or.inr ⟨u,t,r,q,a,b,c,by omega,uUpper u⟩)
  · exact False.elim (noSixteen h.2.2.2.1)

private theorem small_remainder_future_impossible (u t r a b c : Nat)
    (hu : u ≤ 3 ∨ u = 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hth : (t + b) / 10 = 1) (hrh : (r + c) / 10 = 1) : False := by
  have uc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 9 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r <;> omega

theorem same_seventeen_eight_matched_six_excludes_fourteen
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 8) (hPl : carry P i = 0)
    (hMatch : Matched A V i 6)
    (hRun : StateFrame U L i 17 16 14 1 1 0 1 1 1) :
    ((SeventeenEightNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 1 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 1 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ Matched A V (i + 1) 3 ∧
    Q U L (i + 1) ≠ 16 ∧
    ((StateFrame U L (i + 1) 17 16 14 1 1 1 1 1 0 ∧ carry P (W - (i + 1)) = 0) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 17 ∧ R U L (i + 1) = 16 ∧
      Q U L (i + 1) = 14 ∧ carry U (L - (i + 2)) = 0 ∧
      carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9) ∨
     (U (i + 1) = 18 ∧ T U L (i + 1) = 18 ∧ R U L (i + 1) = 17 ∧
      Q U L (i + 1) = 15 ∧ carry U (L - (i + 2)) = 1 ∧
      carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 0 ∧
      carry P (W - (i + 1)) = 1 ∧ U (i + 2) ≤ 9))) ∧ Q U L (i + 1) ≠ 14 := by
  have previous := same_seventeen_eight_matched_six_transition A P U V W L i hA hP hU hT hR hQ hB hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 hPi hPl hMatch hRun
  refine ⟨previous,?_⟩
  intro q14
  have room := matched_terminal_room A V i 6 hi hA0 hGrowA hMatch
  have matched3 := previous.2.2.2.1
  have room2 := matched_terminal_room A V (i + 1) 3 room hA0 hGrowA matched3
  have p9 := previous.2.1
  have lowP := previous.2.2.1
  rcases previous.2.2.2.2.2 with nine | fourteen | fifteen
  · obtain ⟨_u,_t,_r,_ul,_tl,_rl,_a,_b,_c,qFrame⟩ := nine.1
    have q9 := qFrame.1
    omega
  · obtain ⟨u18,t17,_r16,_q14,_uBack,tBack,rBack,pBack,_uUpper⟩ := fourteen
    have farP1 : carry P (W - (i + 2)) = 1 := by
      have he : carry P (W - (i + 1)) =
          (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      rw [p9,pBack] at he
      omega
    have lowP2 : carry P (i + 2) = 0 := by
      have he : carry P (i + 2) = (P (i + 1) + carry P (i + 1)) / 10 := row_low P (i + 1)
      rw [p9,lowP] at he
      exact he
    have lowerP : 9 ≤ P (i + 2) := by
      have he : carry P (W - (i + 2)) =
          (P (i + 2) + carry P (W - (i + 3))) / 10 := row_high P W (i + 2) hP (by omega)
      have bit := row_bit P W (W - (i + 3)) hP (Nat.sub_le _ _)
      rw [farP1] at he
      omega
    have ancestor := same_matched_ancestor_phase_step A P V (i + 1) 3 hA (by omega)
      hGrowA hAP (by decide) matched3
    have upperP : P (i + 2) ≤ 13 := by
      rcases ancestor.2 with ⟨base,bound,_matched,relation⟩ | ⟨_lower,relation⟩ | ⟨_upper,relation⟩
      · change P (i + 2) = 3 + base at relation
        omega
      · change P (i + 2) + 1 = 3 at relation
        omega
      · change P (i + 2) = 3 + 10 at relation
        omega
    have emit : U (i + 2) = P (i + 2) % 10 := by
      have he := row_grow P W (i + 1) hP (by omega) hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega),p9,lowP2,farP1] at he
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
    have uCases : U (i + 2) ≤ 3 ∨ U (i + 2) = 9 := by
      have pc : P (i + 2) = 9 ∨ P (i + 2) = 10 ∨ P (i + 2) = 11 ∨
          P (i + 2) = 12 ∨ P (i + 2) = 13 := by omega
      rcases pc with hp | hp | hp | hp | hp <;> rw [hp] at emit <;> omega
    have ulAfter : carry U (i + 2) = 1 := by
      have he : carry U (i + 2) = (U (i + 1) + carry U (i + 1)) / 10 := row_low U (i + 1)
      rw [u18,previous.1.2.1] at he
      exact he
    have tlAfter : carry (T U L) (i + 2) = 1 := by
      have he : carry (T U L) (i + 2) = (T U L (i + 1) + carry (T U L) (i + 1)) / 10 := row_low (T U L) (i + 1)
      rw [t17,previous.1.2.2.1] at he
      exact he
    have thAfter : (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 = 1 := by
      have he : carry (T U L) (L - (i + 2)) =
          (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 := row_high (T U L) L (i + 2) hT (by omega)
      rw [tBack] at he
      exact he.symm
    have rhAfter : (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 = 1 := by
      have he : carry (R U L) (L - (i + 2)) =
          (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 := row_high (R U L) L (i + 2) hR (by omega)
      rw [rBack] at he
      exact he.symm
    have et : T U L (i + 2) = (U (i + 2) + 1) % 10 +
        (U (i + 2) + carry U (L - (i + 3))) % 10 := by
      simpa only [T,ulAfter,Nat.add_assoc] using row_ng U L (i + 2) hU (by omega) hU0
    have er : R U L (i + 2) = (T U L (i + 2) + 1) % 10 +
        (T U L (i + 2) + carry (T U L) (L - (i + 3))) % 10 := by
      simpa only [R,tlAfter,Nat.add_assoc] using row_ng (T U L) L (i + 2) hT (by omega) hT0
    exact small_remainder_future_impossible (U (i + 2)) (T U L (i + 2)) (R U L (i + 2))
      (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) (carry (R U L) (L - (i + 3)))
      uCases (row_bit U L (L - (i + 3)) hU (Nat.sub_le _ _))
      (row_bit (T U L) L (L - (i + 3)) hT (Nat.sub_le _ _))
      (row_bit (R U L) L (L - (i + 3)) hR (Nat.sub_le _ _)) et er thAfter rhAfter
  · have q15 := fifteen.2.2.2.1
    omega

#print axioms same_next_carries_111_reflected_111_rows
#print axioms same_seventeen_eight_matched_six_transition
#print axioms same_seventeen_eight_matched_six_excludes_fourteen
end P196.Research.SeventeenEightMatchedTransition
