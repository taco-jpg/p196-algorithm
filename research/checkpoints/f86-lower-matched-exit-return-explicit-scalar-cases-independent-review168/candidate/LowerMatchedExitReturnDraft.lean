import LowerNineFiniteMatchedExit
namespace P196.Research.LowerNineMatchedExitReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.ActualAncestorPhaseClosure
open P196.Research.LowerNineFiniteMatchedExit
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
  have index : N - 1 - i = N - (i + 1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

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

private theorem after_high_growing_output (base p k e u : Nat)
    (baseBound : base ≤ 8) (pBound : p ≤ 18) (kBit : k ≤ 1) (eBit : e ≤ 1)
    (high : k = (p + e) / 10)
    (emit : u = (p + 1) % 10 + (base + 10 + k) % 10) :
    (p ≤ 8 ∧ k = 0 ∧ u = p + base + 1) ∨
    (p = 9 ∧ u = base + k) ∨
    (10 ≤ p ∧ k = 1 ∧ u + 8 = p + base) := by
  by_cases small : p ≤ 8
  · have highZero : k = 0 := by omega
    exact Or.inl ⟨small,highZero,by omega⟩
  · by_cases nine : p = 9
    · exact Or.inr (Or.inl ⟨nine,by omega⟩)
    · have highOne : k = 1 := by omega
      exact Or.inr (Or.inr ⟨by omega,highOne,by omega⟩)

theorem same_lower_first_matched_exit_return
    (A P U : Nat → Nat) (V W L i j base : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hLW : L = W + 1) (room : j + 1 < V)
    (hA0 : A 0 = 9) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ k, k < V + 1 → nextColumns A V k = P k)
    (hPU : ∀ k, k < W + 1 → nextColumns P W k = U k)
    (hBase : base ≤ 8) (hMatch : Matched A V j base)
    (hCurrent : P j = base + 10) (hLow : carry P (j + 1) = 1)
    (start : i < j)
    (run : ∀ k, i ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
      carry P (k + 1) = 0 ∧ carry P (W - k) = 1) :
    carry A j = 1 ∧ carry A (V - j) = 0 ∧ A j = base ∧
    carry A (j + 1) = 0 ∧ carry P j = 0 ∧ j + 2 < V ∧ j + 4 < L ∧
    ((P (j + 1) ≤ 8 ∧ carry P (W - (j + 1)) = 0 ∧
        U (j + 1) = P (j + 1) + base + 1) ∨
     (P (j + 1) = 9 ∧ U (j + 1) = base + carry P (W - (j + 1))) ∨
     (10 ≤ P (j + 1) ∧ carry P (W - (j + 1)) = 1 ∧
        U (j + 1) + 8 = P (j + 1) + base)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched A V (j + 1) nextBase ∧
        P (j + 1) = base + nextBase) ∨
     (UpperMismatch A V (j + 1) ∧ P (j + 1) = base + 10 ∧
        U (j + 1) = 2 * base + 2 ∧ carry P (W - (j + 1)) = 1 ∧
        carry P (j + 2) = 1 ∧ carry A (V - (j + 2)) = 1)) := by
  have before : i ≤ j - 1 := by omega
  have beforeLt : j - 1 < j := by omega
  have index : j - 1 + 1 = j := by omega
  have previous := run (j - 1) before beforeLt
  have lowA : carry A j = 1 := by
    simpa only [index] using previous.1.2.1
  have lowP : carry P j = 0 := by
    simpa only [index] using previous.2.2.1
  have earlier := same_lower_ancestor_phase_step A P V (j - 1) hA (by omega)
    hGrowA hAP previous.1
  have backA : carry A (V - j) = 0 := by
    simpa only [index] using earlier.1
  have aValue : A j = base := by
    have equation := hMatch.1
    simpa only [backA,Nat.mul_zero,Nat.add_zero] using equation
  have afterA : carry A (j + 1) = 0 := by
    have equation := hMatch.2
    rw [backA] at equation
    exact equation
  have next := (same_matched_ancestor_phase_step A P V j base hA room hGrowA
    hAP (by omega) hMatch).2
  have kBit := row_bit P W (W - (j + 1)) hP (Nat.sub_le _ _)
  have eBit := row_bit P W (W - (j + 2)) hP (Nat.sub_le _ _)
  have high := row_high P W (j + 1) hP (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at high
  have pBound := hP.2.2.1 (j + 1) (by omega)
  have emission := row_grow P W j hP (by omega) hGrowP
  rw [hPU (j + 1) (by omega),hCurrent,hLow] at emission
  have values := after_high_growing_output base (P (j + 1))
    (carry P (W - (j + 1))) (carry P (W - (j + 2))) (U (j + 1))
    hBase pBound kBit eBit high emission
  have nextResult :
      (j + 2 < V) ∧
      ((∃ nextBase, nextBase ≤ 9 ∧ Matched A V (j + 1) nextBase ∧
          P (j + 1) = base + nextBase) ∨
       (UpperMismatch A V (j + 1) ∧ P (j + 1) = base + 10 ∧
          U (j + 1) = 2 * base + 2 ∧ carry P (W - (j + 1)) = 1 ∧
          carry P (j + 2) = 1 ∧ carry A (V - (j + 2)) = 1)) := by
    rcases next with matched | lower | upper
    · obtain ⟨nextBase,bound,nextMatch,sum⟩ := matched
      have inner := matched_terminal_room A V (j + 1) nextBase room
        (Nat.le_of_eq hA0) hGrowA nextMatch
      exact ⟨by omega,Or.inl ⟨nextBase,bound,nextMatch,sum⟩⟩
    · have nextLow := row_low A (j + 1)
      have nextNine := lower.1.1
      have nextOne := lower.1.2.1
      simp only [Nat.add_assoc,Nat.reduceAdd] at nextLow nextOne
      rw [nextNine,afterA] at nextLow
      omega
    · obtain ⟨nextUpper,pSum⟩ := upper
      have inner : j + 2 < V := by
        have zero := nextUpper.2.1
        by_cases innerRoom : j + 2 < V
        · exact innerRoom
        · have equal : j + 1 + 1 = V := by omega
          rw [equal,hGrowA] at zero
          omega
      have highOne : carry P (W - (j + 1)) = 1 := by omega
      have uValue : U (j + 1) = 2 * base + 2 := by
        rcases values with small | nine | large
        · omega
        · omega
        · omega
      have nextLow := row_low P (j + 1)
      simp only [Nat.add_assoc,Nat.reduceAdd] at nextLow
      rw [pSum,hLow] at nextLow
      have afterP : carry P (j + 2) = 1 := by omega
      have nextHigh := row_high A V (j + 1) hA room
      have nextNine := nextUpper.1
      have nextBack := nextUpper.2.2
      simp only [Nat.add_assoc,Nat.reduceAdd] at nextHigh
      rw [nextNine,nextBack] at nextHigh
      have afterBit := row_bit A V (V - (j + 2)) hA (Nat.sub_le _ _)
      have afterBack : carry A (V - (j + 2)) = 1 := by omega
      exact ⟨inner,Or.inr ⟨nextUpper,pSum,uValue,highOne,afterP,afterBack⟩⟩
  exact ⟨lowA,backA,aValue,afterA,lowP,nextResult.1,by omega,values,nextResult.2⟩

#print axioms same_lower_first_matched_exit_return
end P196.Research.LowerNineMatchedExitReturn
