import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
A source-side restriction for one genuine growing edge whose entire
successor pair word is at most nine. The reflected carry at W-1 is
computed from q 1 and the next reflected carry at W-2; it is not a free
independent bit. The coefficient-nine case keeps both possible bits.
No actual196 occurrence or whole K1 exclusion is asserted.
-/
namespace Direct196Nongrowth.KOneFirstPair

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

/-- Three exhaustive second-column alternatives on the supplied source.
All equalities avoid truncated subtraction. -/
def FirstPairCases (q : Nat → Nat) (W : Nat) : Prop :=
  10 ≤ q 0 ∧ q 0 ≤ 18 ∧
  carry q 1 = 1 ∧ nextColumns q W 0 + 9 = q 0 ∧
  ((q 0 + q 1 ≤ 18 ∧
      carry q 2 = 0 ∧ carry q (W-1) = 0 ∧
      nextColumns q W 1 + 9 = q 0 + q 1) ∨
   (q 1 = 9 ∧
      carry q 2 = 1 ∧
      carry q (W-1) = carry q (W-2) ∧
      nextColumns q W 1 + 10 = q 0 + carry q (W-2)) ∨
   (10 ≤ q 1 ∧ q 0 + q 1 ≤ 27 ∧
      carry q 2 = 1 ∧ carry q (W-1) = 1 ∧
      nextColumns q W 1 + 18 = q 0 + q 1))

/-- The complete all-low successor supplies both required output bounds.
Only the two physical first-column quotients and the true reflected
second-column quotient are used. -/
theorem growing_all_low_first_pair
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (hW : 2 ≤ W) (hG : carry q W = 1)
    (hLow : ∀ i, i < W+1 → nextColumns q W i ≤ 9) :
    FirstPairCases q W := by
  have hA : q 0 ≤ 18 := ha.2.2.1 0 ha.1
  have hB : q 1 ≤ 18 := ha.2.2.1 1 (by omega)
  have hH1 : carry q (W-1) ≤ 1 :=
    carry_bounded q W ha.2.2.1 (W-1) (by omega)
  have hH2 : carry q (W-2) ≤ 1 :=
    carry_bounded q W ha.2.2.1 (W-2) (by omega)
  have hC1 : carry q 1 = q 0 / 10 := by
    simp only [carry, Nat.add_zero]
  have hOuter := next_column_overflow_outer q W ha.1 hG
  have hOuterLow := hLow 0 (by omega)
  have hBack0 := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hBack0
  rw [hG] at hBack0
  have hTen : 10 ≤ q 0 := by omega
  have hOne : carry q 1 = 1 := by omega
  have hHead : nextColumns q W 0 + 9 = q 0 := by omega
  have hSecond := next_column_overflow_interior q W 1
    (by omega) (by omega) ha.2.2.2.1 hG
  have hTop : W-1+1 = W := by omega
  simp only [Nat.reduceAdd, Nat.sub_self, hTop, hG, hOne] at hSecond
  have hSecondLow := hLow 1 (by omega)
  have hLowQuotient : carry q 2 = (q 1 + 1) / 10 := by
    change (q 1 + carry q 1) / 10 = (q 1 + 1) / 10
    rw [hOne]
  have hBack1 := (folded_carry_transition q W 1 (by omega) ha.2.2.2.1).2
  have hIndex : W-1-1 = W-2 := by omega
  rw [hIndex] at hBack1
  refine ⟨hTen, hA, hOne, hHead, ?_⟩
  by_cases hSmall : q 1 ≤ 8
  · have hLowTwo : carry q 2 = 0 := by omega
    have hHighOne : carry q (W-1) = 0 := by omega
    exact Or.inl ⟨by omega, hLowTwo, hHighOne, by omega⟩
  · by_cases hNine : q 1 = 9
    · have hLowTwo : carry q 2 = 1 := by omega
      have hHighSame : carry q (W-1) = carry q (W-2) := by omega
      exact Or.inr (Or.inl ⟨hNine, hLowTwo, hHighSame, by omega⟩)
    · have hLarge : 10 ≤ q 1 := by omega
      have hLowTwo : carry q 2 = 1 := by omega
      have hHighOne : carry q (W-1) = 1 := by omega
      exact Or.inr (Or.inr
        ⟨hLarge, by omega, hLowTwo, hHighOne, by omega⟩)

/-- At maximal outer coefficient, only source second coefficient zero or
nine survives. The nine branch retains the actual reflected carry. -/
theorem first_pair_outer_eighteen
    (q : Nat → Nat) (W : Nat)
    (h : FirstPairCases q W) (hOuter : q 0 = 18) :
    (q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (W-1) = 0 ∧
      nextColumns q W 1 = 9) ∨
    (q 1 = 9 ∧ carry q 2 = 1 ∧
      carry q (W-1) = carry q (W-2) ∧
      nextColumns q W 1 = 8 + carry q (W-2)) := by
  rcases h.2.2.2.2 with hSmall | hNine | hLarge
  · rcases hSmall with ⟨hBound, hLow, hHigh, hEquation⟩
    exact Or.inl ⟨by omega, hLow, hHigh, by omega⟩
  · rcases hNine with ⟨hNine, hLow, hHigh, hEquation⟩
    exact Or.inr ⟨hNine, hLow, hHigh, by omega⟩
  · rcases hLarge with ⟨hTen, hBound, _hLow, _hHigh, _hEquation⟩
    omega

#print axioms growing_all_low_first_pair
#print axioms first_pair_outer_eighteen

end Direct196Nongrowth.KOneFirstPair
