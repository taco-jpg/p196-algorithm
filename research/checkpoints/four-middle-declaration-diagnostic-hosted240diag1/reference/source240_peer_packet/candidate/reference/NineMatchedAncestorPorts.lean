import FutureNineSevenTransition

namespace P196.Research.NineMatchedAncestorPorts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame
open P196.Research.FutureNineSevenTransition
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

def Matched (A : Nat → Nat) (V i base : Nat) : Prop :=
  A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i)

def CarryTransfer (base a low alpha beta delta p : Nat) : Prop :=
  (a + base = p + 9 * beta ∧ low = beta) ∨
  (a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ low = 1 ∧ p + 1 = base) ∨
  (a = 9 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 ∧ low = 0 ∧ p = base + 10)

theorem matched_ancestor_transfer_scalar (base a alpha beta delta p : Nat)
    (hBase : base ≤ 8) (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (base + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10) :
    CarryTransfer base a ((a + alpha) / 10) alpha beta delta p := by
  have baseBound := hBase
  have firstDivision := Nat.mod_add_div (a + alpha) 10
  have secondDivision := Nat.mod_add_div (base + 9 * alpha + beta) 10
  rw [← hCurrent] at secondDivision
  have balance : p + 10 * ((a + alpha) / 10) = a + base + beta := by omega
  have lowBit : (a + alpha) / 10 ≤ 1 := by omega
  have backBit : beta ≤ 1 := by omega
  by_cases matched : (a + alpha) / 10 = beta
  · exact Or.inl ⟨by omega, matched⟩
  · have alternatives : ((a + alpha) / 10 = 1 ∧ beta = 0) ∨
        ((a + alpha) / 10 = 0 ∧ beta = 1) := by omega
    rcases alternatives with ⟨low1, beta0⟩ | ⟨low0, beta1⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, beta0, by omega, low1, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, beta1, by omega, low0, by omega⟩)

def SevenPorts (base a low alpha beta delta p : Nat) : Prop :=
  (p = 2 ∧ base ≤ 2 ∧ a = (2 - base) + 9 * beta ∧ low = beta) ∨
  (p = 11 ∧ 2 ≤ base ∧ a = (11 - base) + 9 * beta ∧ low = beta) ∨
  (p = 2 ∧ base = 3 ∧ a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ low = 1) ∨
  (p = 11 ∧ base = 1 ∧ a = 9 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 ∧ low = 0)

private theorem seven_ports_of_transfer (base a low alpha beta delta p : Nat)
    (hBase : base ≤ 8) (hA : a ≤ 18) (hDelta : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p)
    (hValues : p = 2 ∨ p = 11) : SevenPorts base a low alpha beta delta p := by
  have betaBit : beta ≤ 1 := by omega
  rcases hTransfer with normal | leftWrap | rightWrap
  · obtain ⟨balance, matched⟩ := normal
    rcases hValues with p2 | p11
    · have baseBound : base ≤ 2 := by omega
      exact Or.inl ⟨p2, baseBound, by omega, matched⟩
    · have baseBound : 2 ≤ base := by omega
      exact Or.inr (Or.inl ⟨p11, baseBound, by omega, matched⟩)
  · obtain ⟨a9, alpha1, beta0, delta0, low1, pbase⟩ := leftWrap
    rcases hValues with p2 | p11
    · exact Or.inr (Or.inr (Or.inl ⟨p2, by omega, a9, alpha1, beta0, delta0, low1⟩))
    · omega
  · obtain ⟨a9, alpha0, beta1, delta1, low0, pbase⟩ := rightWrap
    rcases hValues with p2 | p11
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨p11, by omega, a9, alpha0, beta1, delta1, low0⟩))

def TwoPorts (base a low alpha beta delta p k u : Nat) : Prop :=
  CarryTransfer base a low alpha beta delta p ∧ 2 ≤ u ∧
  (u = 2 → p = 0 ∧ k = 0) ∧
  (u = 3 → (p = 1 ∧ k = 0) ∨ (p = 10 ∧ k = 1)) ∧
  (u = 4 → (p = 2 ∧ k = 0) ∨ (p = 11 ∧ k = 1)) ∧
  (u = 9 → p = 7 ∧ a = (7 - base) + 9 * beta ∧ low = beta ∧ k = 0)

private theorem two_ports_scalar (base a alpha beta delta p k n u : Nat)
    (hBase : base ≤ 2) (hA : a ≤ 18) (hAlpha : alpha ≤ 1)
    (hDelta : delta ≤ 1) (hN : n ≤ 1)
    (hCurrent : alpha = (base + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10)
    (hK : k = (p + n) / 10) (hU : u = p % 10 + 2 + k) :
    TwoPorts base a ((a + alpha) / 10) alpha beta delta p k u := by
  have transfer := matched_ancestor_transfer_scalar base a alpha beta delta p
    (by omega) hA hAlpha hDelta hCurrent hBack hP
  have firstMod := Nat.mod_lt (a + alpha) (by decide : 0 < 10)
  have secondMod := Nat.mod_lt (base + 9 * alpha + beta) (by decide : 0 < 10)
  have pBound : p ≤ 18 := by omega
  have kBound : k ≤ 1 := by omega
  have incoming :
      (u = 2 → p = 0 ∧ k = 0) ∧
      (u = 3 → (p = 1 ∧ k = 0) ∨ (p = 10 ∧ k = 1)) ∧
      (u = 4 → (p = 2 ∧ k = 0) ∨ (p = 11 ∧ k = 1)) ∧
      (u = 9 → (p = 7 ∧ k = 0) ∨ (p = 16 ∧ k = 1)) := by
    by_cases pSmall : p < 10
    · have pMod : p % 10 = p := Nat.mod_eq_of_lt pSmall
      rw [pMod] at hU
      omega
    · have pDiv : p / 10 = 1 := by omega
      have division := Nat.mod_add_div p 10
      rw [pDiv] at division
      omega
  refine ⟨transfer, by omega, incoming.1, incoming.2.1, incoming.2.2.1, ?_⟩
  intro u9
  rcases incoming.2.2.2 u9 with ⟨p7, k0⟩ | ⟨p16, k1⟩
  · rcases transfer with normal | leftWrap | rightWrap
    · exact ⟨p7, by omega, normal.2, k0⟩
    · obtain ⟨_, _, _, _, _, pbase⟩ := leftWrap
      omega
    · obtain ⟨_, _, _, _, _, pbase⟩ := rightWrap
      omega
  · rcases transfer with normal | leftWrap | rightWrap
    · have balance := normal.1
      have backBit : beta ≤ 1 := by omega
      omega
    · obtain ⟨_, _, _, _, _, pbase⟩ := leftWrap
      omega
    · obtain ⟨_, _, _, _, _, pbase⟩ := rightWrap
      omega

theorem same_matched_ancestor_transfer
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 8) (hMatch : Matched A V i base) :
    CarryTransfer base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) := by
  obtain ⟨ai, al⟩ := hMatch
  have currentA : carry A (V - i) =
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) / 10 := by
    have he := row_high A V i hA (by omega)
    rw [ai] at he
    exact he
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 :=
    row_high A V (i + 1) hA hi
  have emitP : P (i + 1) = (A (i + 1) + carry A (V - i)) % 10 +
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), al, ai] at he
    exact he
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have he := row_low A (i + 1)
    rw [al] at he
    exact he
  rw [lowA]
  exact matched_ancestor_transfer_scalar base (A (i + 1)) (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    hBase (hA.2.2.1 (i + 1) hi) (row_bit A V (V - i) hA (Nat.sub_le _ _))
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) currentA backA emitP

theorem same_two_phase_ancestor_ports
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base ≤ 2) (hMatch : Matched A V i base) (hPi : P i = 2) :
    TwoPorts base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (U (i + 1)) ∧
      carry P (i + 1) = 0 := by
  obtain ⟨ai, al⟩ := hMatch
  have currentA : carry A (V - i) =
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) / 10 := by
    have he := row_high A V i hA (by omega)
    rw [ai] at he
    exact he
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 :=
    row_high A V (i + 1) hA hi
  have emitP : P (i + 1) = (A (i + 1) + carry A (V - i)) % 10 +
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), al, ai] at he
    exact he
  have lowP : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 :=
    row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = P (i + 1) % 10 + 2 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), lowP, hPi] at he
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hm : (2 + carry P (W - (i + 1))) % 10 =
        2 + carry P (W - (i + 1)) := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.add_zero, hm, Nat.add_assoc] using he
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have he := row_low A (i + 1)
    rw [al] at he
    exact he
  refine ⟨?_, lowP⟩
  rw [lowA]
  exact two_ports_scalar base (A (i + 1)) (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2)))
    (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
    hBase (hA.2.2.1 (i + 1) hi) (row_bit A V (V - i) hA (Nat.sub_le _ _))
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) currentA backA emitP backP emitU

theorem same_seven_phase_ancestor_ports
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
    (hBase : base ≤ 8) (hMatch : Matched A V i base)
    (hPi : P i = 7) (hRun : RunFrame U L i) :
    RunFrame U L (i + 1) ∧ carry P (i + 1) = 0 ∧
      SevenPorts base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
        (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) := by
  obtain ⟨nextRun, pValues, plNext⟩ := same_seven_predecessor_preserves_run_frame
    P U W L i hP hU hT hR hQ hB hLW (by omega) hGrowP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP hBase hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 :=
    row_high A V (i + 1) hA hi
  refine ⟨nextRun, plNext, ?_⟩
  exact seven_ports_of_transfer base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1))
    hBase (hA.2.2.1 (i + 1) hi)
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) backA transfer pValues

#print axioms matched_ancestor_transfer_scalar
#print axioms same_matched_ancestor_transfer
#print axioms same_two_phase_ancestor_ports
#print axioms same_seven_phase_ancestor_ports
end P196.Research.NineMatchedAncestorPorts

