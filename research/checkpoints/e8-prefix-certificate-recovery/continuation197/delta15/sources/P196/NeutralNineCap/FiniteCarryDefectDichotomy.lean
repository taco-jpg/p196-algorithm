import P196.NeutralNineCap.FiniteAlternatingWindow

/-! A finite, unconditional alternative on the same original orbit.
The clock is computed from the actual carry; it is not an external word.
The only nontrivial window input is the finite six-change theorem. -/
namespace NeutralNineCap.FiniteCarryDefectDichotomy
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowSixChanges
open NeutralNineCap.FiniteAlternatingWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- A finite binary word without two equal neighbors has its uniquely
determined alternating phase. No value at the endpoint N is used. -/
private theorem binary_no_repeat_is_alternating
    (c : Nat→Nat) (N : Nat)
    (hb : ∀ i,i<N→c i≤1)
    (hne : ∀ i,i+1<N→c i≠c (i+1)) :
    ∀ i,i<N→c i=(i+c 0)%2 := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h0:=hb 0 hi
    simp only [Nat.zero_add]
    omega
  | succ i ih =>
    intro hi
    have he:=ih (by omega)
    have hcur:=hb i (by omega)
    have hnext:=hb (i+1) hi
    have hd:=hne i (by omega)
    omega

/-- In every original 92-clock window, either one of rows16 through25
has six adjacent-change positions, or two neighboring actual final
carries among clock values0 through91 are equal. This statement does not
assume alternating carries, a cap, a return, or any actual196 entry. -/
theorem ninety_two_window_six_changes_or_equal_carries
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (s : Nat) :
    (∃ t,16≤t ∧ t≤25 ∧
      SixChangeIndices (iterPairs q L (s+t)).1 (iterPairs q L (s+t)).2) ∨
    (∃ i,i<91 ∧
      carry (iterPairs q L (s+i)).2 (iterPairs q L (s+i)).1 =
      carry (iterPairs q L (s+(i+1))).2 (iterPairs q L (s+(i+1))).1) := by
  let c:=fun i => carry (iterPairs q L (s+i)).2 (iterPairs q L (s+i)).1
  have hb : ∀ i,i<92→c i≤1 := by
    intro i _
    have had:=CarryHistory.iterPairs_admissible q L (s+i) hAd
    exact carry_bounded _ _ had.2.2.1 _ (Nat.le_refl _)
  by_cases hr : ∃ i,i<91 ∧ c i=c (i+1)
  · exact Or.inr hr
  · have hne : ∀ i,i+1<92→c i≠c (i+1) := by
      intro i hi he
      exact hr ⟨i,by omega,he⟩
    have hc:=binary_no_repeat_is_alternating c 92 hb hne
    exact Or.inl
      (ninety_two_clock_window_forces_six_changes L q hAd s (c 0) hc)

/-- When the ten displayed original rows all lack six change positions,
an actual equal-carry pair is forced before offset91. This is a necessary
finite obstruction for any proposed low-variation cap history. -/
theorem no_six_changes_forces_equal_carries
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (s : Nat)
    (hlow : ∀ t,16≤t→t≤25→
      ¬SixChangeIndices (iterPairs q L (s+t)).1 (iterPairs q L (s+t)).2) :
    ∃ i,i<91 ∧
      carry (iterPairs q L (s+i)).2 (iterPairs q L (s+i)).1 =
      carry (iterPairs q L (s+(i+1))).2 (iterPairs q L (s+(i+1))).1 := by
  rcases ninety_two_window_six_changes_or_equal_carries L q hAd s with hs|hr
  · obtain ⟨t,h16,h25,hc⟩:=hs
    exact False.elim (hlow t h16 h25 hc)
  · exact hr

#print axioms ninety_two_window_six_changes_or_equal_carries
#print axioms no_six_changes_forces_equal_carries
end NeutralNineCap.FiniteCarryDefectDichotomy
