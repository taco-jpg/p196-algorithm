import ZeroLowFourReturn

namespace P196.Research.ZeroLowNinePhase
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.LowNineElevenSevenTransition P196.Research.ZeroLowFourReturn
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

def ZeroLowNinePorts (p0 p u k : Nat) : Prop :=
  (u = 9 ∧ (p0 = 2 ∨ p0 = 11) ∧ ((p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1))) ∨
  (u = 9 ∧ (p0 = 7 ∨ p0 = 16) ∧ ((p = 2 ∧ k = 0) ∨ (p = 11 ∧ k = 1))) ∨
  (u = 14 ∧ (p0 = 7 ∨ p0 = 16) ∧ ((p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1))) ∨
  (u = 17 ∧ p0 = 7 ∧ p = 9 ∧ k = 1)

private theorem zero_low_nine_incoming_scalar (p0 p low k n u : Nat)
    (hp0 : p0 = 2 ∨ p0 = 7 ∨ p0 = 11 ∨ p0 = 16)
    (hp : p ≤ 18) (hlow : low ≤ 1) (hn : n ≤ 1)
    (hBack : k = (p + n) / 10)
    (he : u = (p + (p0 + low) / 10) % 10 + (p0 + k) % 10)
    (hValues : u = 9 ∨ u = 14 ∨ u = 17 ∨ u = 18) :
    ZeroLowNinePorts p0 p u k := by
  have pc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
  have lc : low = 0 ∨ low = 1 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases hp0 with rfl | rfl | rfl | rfl <;>
    rcases pc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases lc with rfl | rfl <;> rcases nc with rfl | rfl <;>
    subst k u <;> simp_all [ZeroLowNinePorts]

theorem same_zero_low_nine_four_predecessor_phase
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 7 ∨ P i = 11 ∨ P i = 16)
    (hRun : StateFrame U L i 9 9 9 0 0 0 1 1 1) :
    (ZeroLowNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
     carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧ carry (R U L) (i + 1) = 0 ∧
     (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))) ∧
    ZeroLowNinePorts (P i) (P (i + 1)) (U (i + 1)) (carry P (W - (i + 1))) ∧
    ((P i = 2 ∨ P i = 7) → carry P (i + 1) = 0) ∧
    ((P i = 11 ∨ P i = 16) → carry P (i + 1) = 1) ∧
    (StateFrame U L (i + 1) 9 9 9 0 0 0 1 1 1 ∨
     StateFrame U L (i + 1) 14 9 9 0 0 0 1 1 1 ∨
     StateFrame U L (i + 1) 17 14 9 0 0 0 0 1 1) := by
  obtain ⟨ui,ti,ri,uli,tli,rli,uh,th,rh,qFrame⟩ := hRun
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i,ui,uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i,ti,tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i,ri,rli]
  have rows := same_next_carries_000_reflected_111_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall ulNext tlNext rlNext uh th rh qFrame
  have values : U (i + 1) = 9 ∨ U (i + 1) = 14 ∨ U (i + 1) = 17 ∨ U (i + 1) = 18 := by
    rcases rows.1 with h | h | h | h <;> omega
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega),row_low P i] at ep
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP hi
  have lowBit := row_bit P W i hP (by omega)
  have ports := zero_low_nine_incoming_scalar (P i) (P (i + 1)) (carry P i)
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) hPi
    (hP.2.2.1 (i + 1) hi) lowBit (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _))
    backP ep values
  have pLow := row_low P i
  refine ⟨rows,ports,?_,?_,?_⟩
  · intro cases
    rcases cases with p2 | p7
    · rw [p2] at pLow; omega
    · rw [p7] at pLow; omega
  · intro cases
    rcases cases with p11 | p16
    · rw [p11] at pLow; omega
    · rw [p16] at pLow; omega
  · have no18 : U (i + 1) ≠ 18 := by
      intro u18
      rcases ports with h | h | h | h <;> omega
    rcases rows.1 with h9 | h14 | h17 | h18
    · obtain ⟨u,t,r,q,a,b,c⟩ := h9
      exact Or.inl ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩
    · obtain ⟨u,t,r,q,a,b,c⟩ := h14
      exact Or.inr (Or.inl ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩)
    · obtain ⟨u,t,r,q,a,b,c⟩ := h17
      exact Or.inr (Or.inr ⟨u,t,r,ulNext,tlNext,rlNext,a,b,c,rows.2.2.2.2 q⟩)
    · exact False.elim (no18 h18.1)

#print axioms same_zero_low_nine_four_predecessor_phase
end P196.Research.ZeroLowNinePhase
