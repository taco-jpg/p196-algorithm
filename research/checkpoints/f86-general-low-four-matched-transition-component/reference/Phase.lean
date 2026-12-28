import LowNineSixteenTransition

namespace P196.Research.ActualAncestorPhaseClosure
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.LowNineSixteenTransition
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

def LowerMismatch (A : Nat → Nat) (V i : Nat) : Prop :=
  A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0

def UpperMismatch (A : Nat → Nat) (V i : Nat) : Prop :=
  A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1

def AncestorPhase (A : Nat → Nat) (V i : Nat) : Prop :=
  (∃ base, base ≤ 9 ∧ Matched A V i base) ∨ LowerMismatch A V i ∨ UpperMismatch A V i

theorem same_matched_ancestor_phase_step
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (hMatch : Matched A V i base) :
    CarryTransfer base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) = base + nextBase) ∨
     (LowerMismatch A V (i + 1) ∧ P (i + 1) + 1 = base) ∨
     (UpperMismatch A V (i + 1) ∧ P (i + 1) = base + 10)) := by
  have transfer := same_matched_ancestor_transfer_through_nine A P V i base hA hi hGrowA hAP hBase hMatch
  have back : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have digit := hA.2.2.1 (i + 1) hi
  have after := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have beta := row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  refine ⟨transfer, ?_⟩
  rcases transfer with normal | lower | upper
  · have balance := normal.1
    have cases : carry A (V - (i + 1)) = 0 ∨ carry A (V - (i + 1)) = 1 := by omega
    rcases cases with b0 | b1
    · refine Or.inl ⟨A (i + 1), by omega, ?_, by omega⟩
      exact ⟨by simp only [b0, Nat.mul_zero, Nat.add_zero], normal.2⟩
    · refine Or.inl ⟨A (i + 1) - 9, by omega, ?_, by omega⟩
      exact ⟨by omega, normal.2⟩
  · obtain ⟨a9, _alpha1, beta0, _delta0, low1, pbase⟩ := lower
    exact Or.inr (Or.inl ⟨⟨a9, low1, beta0⟩, pbase⟩)
  · obtain ⟨a9, _alpha0, beta1, _delta1, low0, pbase⟩ := upper
    exact Or.inr (Or.inr ⟨⟨a9, low0, beta1⟩, pbase⟩)

theorem same_lower_ancestor_phase_step
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hLower : LowerMismatch A V i) :
    carry A (V - (i + 1)) = 0 ∧
    ((∃ nextBase, nextBase ≤ 8 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) = nextBase + 10) ∨
     (LowerMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 0)) := by
  obtain ⟨ai, al, ah⟩ := hLower
  have current := row_high A V i hA (by omega)
  rw [ai, ah] at current
  have beta := row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  have beta0 : carry A (V - (i + 1)) = 0 := by omega
  have back : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  rw [beta0] at back
  have aBound : A (i + 1) ≤ 9 := by omega
  have low : carry A (i + 2) = (A (i + 1) + 1) / 10 := by
    have he := row_low A (i + 1)
    rw [al] at he
    exact he
  have emit : P (i + 1) = (A (i + 1) + 1) % 10 + 9 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), ai, al, beta0] at he
    exact he
  refine ⟨beta0, ?_⟩
  by_cases a9 : A (i + 1) = 9
  · have nextLow : carry A (i + 2) = 1 := by rw [a9] at low; exact low
    have p9 : P (i + 1) = 9 := by rw [a9] at emit; exact emit
    exact Or.inr ⟨⟨a9, nextLow, beta0⟩, p9, by omega⟩
  · have small : A (i + 1) + 1 < 10 := by omega
    have nextLow : carry A (i + 2) = 0 := by omega
    have pSum : P (i + 1) = A (i + 1) + 10 := by
      rw [Nat.mod_eq_of_lt small] at emit
      omega
    exact Or.inl ⟨A (i + 1), by omega,
      ⟨by simp only [beta0, Nat.mul_zero, Nat.add_zero], by
        change carry A (i + 2) = carry A (V - (i + 1))
        omega⟩, pSum⟩

theorem same_upper_ancestor_phase_step
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hUpper : UpperMismatch A V i) :
    carry A (V - (i + 1)) = 1 ∧
    ((∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) + 1 = nextBase) ∨
     (UpperMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 1)) := by
  obtain ⟨ai, al, ah⟩ := hUpper
  have current := row_high A V i hA (by omega)
  rw [ai, ah] at current
  have beta := row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  have beta1 : carry A (V - (i + 1)) = 1 := by omega
  have back : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  rw [beta1] at back
  have digit := hA.2.2.1 (i + 1) hi
  have after := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  have aLower : 9 ≤ A (i + 1) := by omega
  have low : carry A (i + 2) = A (i + 1) / 10 := by
    have he := row_low A (i + 1)
    simpa only [al, Nat.add_zero] using he
  have emit : P (i + 1) = A (i + 1) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), ai, al, beta1] at he
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he
  refine ⟨beta1, ?_⟩
  by_cases a9 : A (i + 1) = 9
  · have nextLow : carry A (i + 2) = 0 := by rw [a9] at low; exact low
    have p9 : P (i + 1) = 9 := by rw [a9] at emit; exact emit
    exact Or.inr ⟨⟨a9, nextLow, beta1⟩, p9, by omega⟩
  · have div : A (i + 1) / 10 = 1 := by omega
    have division := Nat.mod_add_div (A (i + 1)) 10
    rw [div] at division
    exact Or.inl ⟨A (i + 1) - 9, by omega, by omega,
      ⟨by omega, by
        change carry A (i + 2) = carry A (V - (i + 1))
        omega⟩, by omega⟩

theorem same_ancestor_phase_successor
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPhase : AncestorPhase A V i) : AncestorPhase A V (i + 1) := by
  rcases hPhase with ⟨base, bounded, matched⟩ | lower | upper
  · have step := same_matched_ancestor_phase_step A P V i base hA hi hGrowA hAP bounded matched
    rcases step.2 with ⟨nextBase, bound, nextMatch, _sum⟩ | ⟨nextLower, _pbase⟩ | ⟨nextUpper, _pbase⟩
    · exact Or.inl ⟨nextBase, bound, nextMatch⟩
    · exact Or.inr (Or.inl nextLower)
    · exact Or.inr (Or.inr nextUpper)
  · have step := same_lower_ancestor_phase_step A P V i hA hi hGrowA hAP lower
    rcases step.2 with ⟨nextBase, bound, matched, _sum⟩ | ⟨nextLower, _p9, _back⟩
    · exact Or.inl ⟨nextBase, by omega, matched⟩
    · exact Or.inr (Or.inl nextLower)
  · have step := same_upper_ancestor_phase_step A P V i hA hi hGrowA hAP upper
    rcases step.2 with ⟨nextBase, _positive, bound, matched, _sum⟩ | ⟨nextUpper, _p9, _back⟩
    · exact Or.inl ⟨nextBase, bound, matched⟩
    · exact Or.inr (Or.inr nextUpper)

theorem same_ancestor_phase_propagates
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPhase : AncestorPhase A V i) :
    ∀ j, i ≤ j → j < V → AncestorPhase A V j := by
  have steps : ∀ n, i + n < V → AncestorPhase A V (i + n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact hPhase
    | succ n ih =>
      intro hn
      have previous := ih (by omega)
      exact same_ancestor_phase_successor A P V (i + n) hA (by omega) hGrowA hAP previous
  intro j hij hj
  have eq : i + (j - i) = j := by omega
  have result := steps (j - i) (by omega)
  rw [eq] at result
  exact result

theorem same_terminal_ancestor_phase
    (A : Nat → Nat) (V : Nat)
    (hA : Admissible V A) (hGrowA : carry A V = 1) (hHead : A 0 ≤ 9)
    (hPhase : AncestorPhase A V (V - 1)) :
    LowerMismatch A V (V - 1) ∧ A 0 = 9 ∧ carry A (V - 1) = 1 := by
  have positive := hA.1
  have lastLt : V - 1 < V := by omega
  have lastSucc : V - 1 + 1 = V := by omega
  have lower : LowerMismatch A V (V - 1) := by
    rcases hPhase with ⟨base, _bound, matched⟩ | lower | upper
    · have room := matched_terminal_room A V (V - 1) base lastLt hHead hGrowA matched
      omega
    · exact lower
    · have lastLow := upper.2.1
      rw [lastSucc, hGrowA] at lastLow
      omega
  have symmetry := hA.2.2.2.1 (V - 1) lastLt
  have reflected : V - 1 - (V - 1) = 0 := Nat.sub_self _
  rw [reflected] at symmetry
  have head9 : A 0 = 9 := by have a9 := lower.1; omega
  have bit := row_bit A V (V - 1) hA (Nat.sub_le _ _)
  have lastLow := row_low A (V - 1)
  rw [lastSucc, hGrowA, lower.1] at lastLow
  exact ⟨lower, head9, by omega⟩

#print axioms same_matched_ancestor_phase_step
#print axioms same_lower_ancestor_phase_step
#print axioms same_upper_ancestor_phase_step
#print axioms same_ancestor_phase_successor
#print axioms same_ancestor_phase_propagates
#print axioms same_terminal_ancestor_phase
end P196.Research.ActualAncestorPhaseClosure
