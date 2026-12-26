import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Three supplied SAME incoming edges before outer5 force a growth at one
of the three positions. All positive widths, including width1, are covered.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

def OuterFiveIncomingGrowthCases
    (u t s : Nat → Nat) (U T S R : Nat) : Prop :=
  (carry s S = 1 ∧ s 0 = 14 ∧ R = S+1) ∨
  (carry s S = 0 ∧ s 0 = 2 ∧ S = R ∧
    carry t T = 1 ∧ t 0 = 11 ∧ S = T+1) ∨
  (carry s S = 0 ∧ s 0 = 2 ∧ S = R ∧
    carry t T = 0 ∧ t 0 = 1 ∧ T = S ∧
    carry u U = 1 ∧ u 0 = 10 ∧ T = U+1)

private theorem nongrowth_outer_formula
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hNG : carry q L = 0) :
    nextColumns q L 0 = 2 * q 0 + carry q (L-1) := by
  have hHigh := (folded_carry_transition q L 0 hq.1 hq.2.2.2.1).2
  change carry q L = (q 0 + carry q (L-1)) / 10 at hHigh
  rw [hNG] at hHigh
  have hBelow : q 0 + carry q (L-1) < 10 := by omega
  have hLow : q 0 < 10 := by omega
  have hOut := folded_emission_no_overflow q L 0 hq.1 hq.2.2.2.1 hNG
  change nextColumns q L 0 = q 0 % 10 + (q 0 + carry q (L-1)) % 10 at hOut
  rw [Nat.mod_eq_of_lt hLow, Nat.mod_eq_of_lt hBelow] at hOut
  omega

private theorem growing_small_outer
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hG : carry q L = 1) (hSmall : nextColumns q L 0 ≤ 9) :
    q 0 = nextColumns q L 0 + 9 := by
  have hHigh := (folded_carry_transition q L 0 hq.1 hq.2.2.2.1).2
  change carry q L = (q 0 + carry q (L-1)) / 10 at hHigh
  rw [hG] at hHigh
  have hHighBit := carry_bounded q L hq.2.2.1 (L-1) (by omega)
  have hLowBit := carry_bounded q L hq.2.2.1 1 (Nat.succ_le_of_lt hq.1)
  have hOut := next_column_overflow_outer q L hq.1 hG
  omega

private theorem outer_five_incoming_clock
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hOut : nextColumns q L 0 = 5) :
    (carry q L = 1 ∧ q 0 = 14) ∨ (carry q L = 0 ∧ q 0 = 2) := by
  have hClock := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  by_cases hNG : carry q L = 0
  · have hFormula := nongrowth_outer_formula q L hq hNG
    have hBit := carry_bounded q L hq.2.2.1 (L-1) (by omega)
    exact Or.inr ⟨hNG, by omega⟩
  · have hG : carry q L = 1 := by omega
    have hHead := growing_small_outer q L hq hG (by omega)
    exact Or.inl ⟨hG, by omega⟩

private theorem outer_two_incoming_clock
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hOut : nextColumns q L 0 = 2) :
    (carry q L = 1 ∧ q 0 = 11) ∨ (carry q L = 0 ∧ q 0 = 1) := by
  have hClock := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  by_cases hNG : carry q L = 0
  · have hFormula := nongrowth_outer_formula q L hq hNG
    have hBit := carry_bounded q L hq.2.2.1 (L-1) (by omega)
    exact Or.inr ⟨hNG, by omega⟩
  · have hG : carry q L = 1 := by omega
    have hHead := growing_small_outer q L hq hG (by omega)
    exact Or.inl ⟨hG, by omega⟩

private theorem outer_one_incoming_clock
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hOut : nextColumns q L 0 = 1) :
    carry q L = 1 ∧ q 0 = 10 := by
  have hClock := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hG : carry q L = 1 := by
    by_cases hNG : carry q L = 0
    · have hFormula := nongrowth_outer_formula q L hq hNG
      have hPositive : 0 < q 0 := hq.2.1
      omega
    · omega
  have hHead := growing_small_outer q L hq hG (by omega)
  exact ⟨hG, by omega⟩

/-- The three supplied incoming edges have a bounded growth placement.
The alternatives retain the exact source heads and resulting widths. -/
theorem outer_five_two_incoming_growth_cases
    (u t s r : Nat → Nat) (U T S R : Nat)
    (hu : Admissible U u) (ht : Admissible T t)
    (hs : Admissible S s) (hr : Admissible R r)
    (hwUT : nextWidth u U = T)
    (hut : ∀ i, i < T → nextColumns u U i = t i)
    (hwTS : nextWidth t T = S)
    (hts : ∀ i, i < S → nextColumns t T i = s i)
    (hwSR : nextWidth s S = R)
    (hsr : ∀ i, i < R → nextColumns s S i = r i)
    (hr0 : r 0 = 5) :
    OuterFiveIncomingGrowthCases u t s U T S R := by
  have hsOut : nextColumns s S 0 = 5 := (hsr 0 hr.1).trans hr0
  rcases outer_five_incoming_clock s S hs hsOut with hsGrow | hsStay
  · obtain ⟨hsG, hs0⟩ := hsGrow
    have hRS : R = S+1 := by
      simpa only [nextWidth, hsG, Nat.one_ne_zero, if_false] using hwSR.symm
    exact Or.inl ⟨hsG, hs0, hRS⟩
  · obtain ⟨hsNG, hs0⟩ := hsStay
    have hSR : S = R := by
      simpa only [nextWidth, hsNG, if_pos] using hwSR
    have htOut : nextColumns t T 0 = 2 := (hts 0 hs.1).trans hs0
    rcases outer_two_incoming_clock t T ht htOut with htGrow | htStay
    · obtain ⟨htG, ht0⟩ := htGrow
      have hST : S = T+1 := by
        simpa only [nextWidth, htG, Nat.one_ne_zero, if_false] using hwTS.symm
      exact Or.inr (Or.inl ⟨hsNG, hs0, hSR, htG, ht0, hST⟩)
    · obtain ⟨htNG, ht0⟩ := htStay
      have hTS : T = S := by
        simpa only [nextWidth, htNG, if_pos] using hwTS
      have huOut : nextColumns u U 0 = 1 := (hut 0 ht.1).trans ht0
      obtain ⟨huG, hu0⟩ := outer_one_incoming_clock u U hu huOut
      have hTU : T = U+1 := by
        simpa only [nextWidth, huG, Nat.one_ne_zero, if_false] using hwUT.symm
      exact Or.inr (Or.inr ⟨hsNG, hs0, hSR, htNG, ht0, hTS, huG, hu0, hTU⟩)

#print axioms outer_five_two_incoming_growth_cases

end P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming
