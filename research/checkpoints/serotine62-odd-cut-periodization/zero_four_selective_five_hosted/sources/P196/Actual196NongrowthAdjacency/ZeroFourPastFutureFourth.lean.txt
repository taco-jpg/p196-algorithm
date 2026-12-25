import P196.Actual196NongrowthAdjacency.ZeroFourFutureFourth
import P196.Actual196NongrowthAdjacency.OuterElevenSupport

/-! Source only; no compilation or replay is claimed.
The same U,T,R,Q words and all actual carries remain shared through the
three preceding nongrowth steps and the supplied zero-four future.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem fourth_indices (L : Nat) (hL : 4 ≤ L) :
    3 ≤ L ∧ 3 < L ∧ L-1-3 = L-4 := by
  exact ⟨by omega, by omega, by omega⟩

private theorem zero_second_profile (b c h k j : Nat)
    (hc : c ≤ 18) (hh : h ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (hbEq : b = 7%10+(7+h)%10)
    (hcEq : c = b%10+(b+k)%10)
    (hcarry : (c+j)/10 = 1)
    (hout : 0 = c%10+(c+j)%10) :
    b = 15 ∧ c = 10 ∧ h = 1 ∧ k = 0 ∧ j = 0 := by
  have hc10 : c = 10 := by omega
  have hj0 : j = 0 := by omega
  have hbLinear : b = 14+h := by omega
  have hcLinear : c = 8+2*h+k := by omega
  have hh1 : h = 1 := by omega
  have hk0 : k = 0 := by omega
  have hb15 : b = 15 := by omega
  exact ⟨hb15,hc10,hh1,hk0,hj0⟩

private theorem zero_four_third_profile (x y z a b c : Nat)
    (hx : x = 10 ∨ x = 11)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = x%10+(x+a)%10)
    (hT : 0 = (y+b)/10)
    (hz : z = (y+1)%10+(y+b)%10)
    (hR : 0 = (z+c)/10)
    (hout : 4 = (z+1)%10+(z+c)%10) :
    x = 10 ∧ y = 0 ∧ z = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
  rcases hx with h10 | h11
  · refine ⟨h10,?_,?_,?_,?_,?_⟩ <;> omega
  · omega


private theorem fourth_scalar_cases (x y z a b c q : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (x+a)/10 = 0)
    (hy : y = (x+1)%10+(x+a)%10)
    (hT : (y+b)/10 = 0)
    (hz : z = y%10+(y+b)%10)
    (hR : (z+c)/10 = 1)
    (hq : q = z%10+(z+c)%10)
    (hallowed : q ∈ [5,9,14]) :
    (x,q,a,b,c) = (1,9,1,1,1) ∨
    (x,q,a,b,c) = (2,5,1,0,1) ∨
    (x,q,a,b,c) = (3,9,0,0,1) ∨
    (x,q,a,b,c) = (3,14,1,1,0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hallowed
  simp only [Prod.mk.injEq]
  have hx8 : x ≤ 8 := by
    by_cases hx9 : x = 9
    · rcases hallowed with h5 | h9 | h14 <;> omega
    · omega
  have hyLinear : y = 2*x+1+a := by omega
  have hzLinear : z = 2*y+b := by omega
  rcases hallowed with h5 | h9 | h14
  · right; left
    exact ⟨by omega, h5, by omega, by omega, by omega⟩
  · have hzCases : z = 9 ∨ z = 14 := by omega
    rcases hzCases with hz9 | hz14
    · left
      exact ⟨by omega, h9, by omega, by omega, by omega⟩
    · right; right; left
      exact ⟨by omega, h9, by omega, by omega, by omega⟩
  · right; right; right
    exact ⟨by omega, h14, by omega, by omega, by omega⟩

private theorem fourth_projection (x q a b c : Nat)
    (hcases :
      (x,q,a,b,c) = (1,9,1,1,1) ∨
      (x,q,a,b,c) = (2,5,1,0,1) ∨
      (x,q,a,b,c) = (3,9,0,0,1) ∨
      (x,q,a,b,c) = (3,14,1,1,0)) :
    x ∈ [1,2,3] := by
  simp only [Prod.mk.injEq] at hcases
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hcases with h | h | h | h <;> omega

/-- Four literal cases at the SAME fourth column. The supplied future
belongs to Q U L itself; no fresh row or inward carry is selected. -/
theorem same_word_past_future_fourth
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 4 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ0 : Q U L 0 = 11)
    (hUone : U 1 = 7) (hUtwo : U 2 = 10 ∨ U 2 = 11)
    (hQone : Q U L 1 = 0) (hQtwo : Q U L 2 = 4)
    (hg : carry (Q U L) L = 1)
    (hA : carry (nextColumns (Q U L) L) (L+1) = 0)
    (hB : carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0)
    (hS2 : nextColumns (nextColumns (nextColumns (Q U L) L) (L+1))
      (L+1) 2 ≤ 9) :
    U 2 = 10 ∧ T U L 2 = 0 ∧ R U L 2 = 1 ∧
    carry U (L-3) = 0 ∧ carry (T U L) (L-3) = 0 ∧
    carry (R U L) (L-3) = 1 ∧ U 3 ∈ [1,2,3] ∧
    ((U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (1,9,1,1,1) ∨
     (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (2,5,1,0,1) ∨
     (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (3,9,0,0,1) ∨
     (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (3,14,1,1,0)) := by

  obtain ⟨hL3, hi, hindex⟩ := fourth_indices L hL
  have hTd : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hRd : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hTd
  have hQd : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hRd
  obtain ⟨_, _, hRoneBound, hUhigh2Bound, hThigh2Bound, hRhigh2Bound,
      _, hToneEq, _, hRoneEq, hRoneCarry, hQoneEq⟩ :=
    second_column_data U L hU hL3 hcU hcT hcR hQ0
  rw [hUone] at hToneEq
  rw [hQone] at hQoneEq
  obtain ⟨hTone, hRone, hUhigh2, hThigh2, hRhigh2⟩ :=
    zero_second_profile (T U L 1) (R U L 1)
      (carry U (L-2)) (carry (T U L) (L-2)) (carry (R U L) (L-2))
      hRoneBound hUhigh2Bound hThigh2Bound hRhigh2Bound
      hToneEq hRoneEq hRoneCarry hQoneEq
  obtain ⟨_, _, _, hUhigh3Bound, hThigh3Bound, hRhigh3Bound,
      _, hTtwoEq, hTtwoCarry, hRtwoEq, hRtwoCarry, hQtwoEq⟩ :=
    third_column_data U L hU hL3 hcU hcT hcR hQ0
  rw [hUone] at hTtwoEq
  change T U L 2 = U 2 % 10 + (U 2 + carry U (L-3)) % 10 at hTtwoEq
  rw [hTone] at hRtwoEq
  change R U L 2 = (T U L 2 + 1) % 10 +
    (T U L 2 + carry (T U L) (L-3)) % 10 at hRtwoEq
  rw [hRone, hQtwo] at hQtwoEq
  change 4 = (R U L 2 + 1) % 10 +
    (R U L 2 + carry (R U L) (L-3)) % 10 at hQtwoEq
  rw [hThigh2] at hTtwoCarry
  rw [hRhigh2] at hRtwoCarry
  obtain ⟨hUtwo10, hTtwo0, hRtwo1, hUhigh3, hThigh3, hRhigh3⟩ :=
    zero_four_third_profile (U 2) (T U L 2) (R U L 2)
      (carry U (L-3)) (carry (T U L) (L-3)) (carry (R U L) (L-3))
      hUtwo hUhigh3Bound hThigh3Bound hRhigh3Bound
      hTtwoEq hTtwoCarry hRtwoEq hRtwoCarry hQtwoEq

  obtain ⟨_, _, _, hUlow1, hTlow1, hRlow1, _, _, _⟩ :=
    outer_chain U L hU hL3 hcU hcT hcR hQ0
  have hUlow2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    rw [hUone, hUlow1]
  have hUlow3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    rw [hUtwo10, hUlow2]
  have hTlow2 : carry (T U L) 2 = 1 := by
    change (T U L 1 + carry (T U L) 1) / 10 = 1
    rw [hTone, hTlow1]
  have hTlow3 : carry (T U L) 3 = 0 := by
    change (T U L 2 + carry (T U L) 2) / 10 = 0
    rw [hTtwo0, hTlow2]
  have hRlow2 : carry (R U L) 2 = 1 := by
    change (R U L 1 + carry (R U L) 1) / 10 = 1
    rw [hRone, hRlow1]
  have hRlow3 : carry (R U L) 3 = 0 := by
    change (R U L 2 + carry (R U L) 2) / 10 = 0
    rw [hRtwo1, hRlow2]
  have hUtransition := (folded_carry_transition U L 3 hi hU.2.2.2.1).2
  have hTtransition :=
    (folded_carry_transition (T U L) L 3 hi hTd.2.2.2.1).2
  have hRtransition :=
    (folded_carry_transition (R U L) L 3 hi hRd.2.2.2.1).2
  rw [hindex, hUhigh3] at hUtransition
  rw [hindex, hThigh3] at hTtransition
  rw [hindex, hRhigh3] at hRtransition
  have hUemit := folded_emission_no_overflow U L 3 hi hU.2.2.2.1 hcU
  have hTemit :=
    folded_emission_no_overflow (T U L) L 3 hi hTd.2.2.2.1 hcT
  have hRemit :=
    folded_emission_no_overflow (R U L) L 3 hi hRd.2.2.2.1 hcR
  simp only [hindex, hUlow3] at hUemit
  simp only [hindex, hTlow3, Nat.add_zero] at hTemit
  simp only [hindex, hRlow3, Nat.add_zero] at hRemit
  change T U L 3 = (U 3 + 1) % 10 +
    (U 3 + carry U (L-4)) % 10 at hUemit
  change R U L 3 = T U L 3 % 10 +
    (T U L 3 + carry (T U L) (L-4)) % 10 at hTemit
  change Q U L 3 = R U L 3 % 10 +
    (R U L 3 + carry (R U L) (L-4)) % 10 at hRemit

  have hUa := carry_bounded U L hU.2.2.1 (L-4) (Nat.sub_le L 4)
  have hTa := carry_bounded (T U L) L hTd.2.2.1 (L-4) (Nat.sub_le L 4)
  have hRa := carry_bounded (R U L) L hRd.2.2.1 (L-4) (Nat.sub_le L 4)
  have hallowed := ZeroFourFutureFourth.shared_future_fourth (Q U L) L
    hQd hL hQ0 hQone hQtwo hg hA hB hS2
  have hcases := fourth_scalar_cases (U 3) (T U L 3) (R U L 3)
    (carry U (L-4)) (carry (T U L) (L-4)) (carry (R U L) (L-4))
    (Q U L 3) hUa hTa hRa hUtransition.symm hUemit
    hTtransition.symm hTemit hRtransition.symm hRemit hallowed
  have hsmall := fourth_projection (U 3) (Q U L 3)
    (carry U (L-4)) (carry (T U L) (L-4)) (carry (R U L) (L-4)) hcases
  exact ⟨hUtwo10, hTtwo0, hRtwo1, hUhigh3, hThigh3, hRhigh3, hsmall, hcases⟩

#print axioms same_word_past_future_fourth

end P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth
