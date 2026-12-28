import SeventeenOneNineNineAncestor26

namespace P196.Research.NinePhaseElevenPorts
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def Ports (base a lowA alpha beta delta p k n u : Nat) : Prop :=
  (u = 9 → p = 7 ∧ a + base = 7 + 9 * beta ∧ lowA = beta ∧ k = 0) ∧
  (u = 1 → p = 9 ∧ a + base = 9 + 9 * beta ∧ lowA = beta ∧ k = 0 ∧ n = 0) ∧
  (u = 2 → p = 9 ∧ a + base = 9 + 9 * beta ∧ lowA = beta ∧ k = 1 ∧ n = 1) ∧
  (u = 3 → p = 10 ∧ a + base = 10 + 9 * beta ∧ lowA = beta ∧ k = 1) ∧
  (u = 4 → (p = 11 ∧ a + base = 11 + 9 * beta ∧ lowA = beta ∧ k = 1) ∨
    (base = 3 ∧ a = 9 ∧ p = 2 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ lowA = 1 ∧ k = 0))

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

theorem phase_eleven_ports_scalar (base a alpha beta delta p k n u : Nat)
    (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1) (hN : n ≤ 1)
    (hBase : base = 3 ∨ base = 5)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10)
    (hK : k = (p + n) / 10) (hU : u = (p + 1) % 10 + 1 + k) :
    Ports base a ((a + alpha) / 10) alpha beta delta p k n u := by
  have ac : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
  have xc : alpha = 0 ∨ alpha = 1 := by omega
  have dc : delta = 0 ∨ delta = 1 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases hBase with b | b <;>
    rcases ac with aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase | aCase <;>
    rcases xc with x | x <;> rcases dc with d | d <;> rcases nc with nCase | nCase <;>
    subst base a alpha delta n beta p k u <;> simp_all [Ports]

theorem same_phase_eleven_ports
    (A P U : Nat → Nat) (V W i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hBase : base = 3 ∨ base = 5)
    (hAi : A i = base + 9 * carry A (V - i))
    (hAlow : carry A (i + 1) = carry A (V - i)) (hPi : P i = 11) :
    Ports base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) := by
  have backA : carry A (V - (i + 1)) = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high A V (i + 1) hA hi
  have emitP : P (i + 1) = (A (i + 1) + carry A (V - i)) % 10 +
      (base + 9 * carry A (V - i) + carry A (V - (i + 1))) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAlow, hAi] at he
    exact he
  have lowP : carry P (i + 1) = 1 := by
    have hb := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have backP : carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), lowP, hPi] at he
    have hb := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have lowA : carry A (i + 2) = (A (i + 1) + carry A (V - i)) / 10 := by
    have he := row_low A (i + 1)
    rw [hAlow] at he
    simpa only [Nat.add_assoc] using he
  rw [lowA]
  exact phase_eleven_ports_scalar base (A (i + 1)) (carry A (V - i))
    (carry A (V - (i + 1))) (carry A (V - (i + 2)))
    (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - i) hA (Nat.sub_le _ _))
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) hBase backA emitP backP emitU

#print axioms phase_eleven_ports_scalar
#print axioms same_phase_eleven_ports
end P196.Research.NinePhaseElevenPorts
