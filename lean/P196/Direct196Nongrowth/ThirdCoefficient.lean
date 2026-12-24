import P196.Direct196Nongrowth.TwoOverflowPrefix

/-! Third-column restrictions for an actual overflowing source whose
complete successor satisfies the small-output grammar. No finite table
or independently selected carry is used. -/

namespace Direct196Nongrowth

set_option Elab.async false
set_option maxHeartbeats 2000000

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

private theorem third_prefix_data (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1)) :
    3 ≤ L ∧ q 0 = 9 ∧ 10 ≤ q 1 ∧ q 1 ≤ 18 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧
      nextColumns q L 1 = q 1 - 10 := by
  obtain ⟨hwide, hzero, hone⟩ := overflow_before_small_grammar_prefix q L ha hg hgrammar
  have hbound := ha.2.2.1 1 (by omega)
  have hL : 3 ≤ L := by
    by_cases he : L = 2
    · have hs := ha.2.2.2.1 0 ha.1
      rw [show L - 1 - 0 = 1 by omega] at hs
      omega
    · omega
  have hc1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [hzero] <;> decide
  have hc2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hc1]
    omega
  have htop := carry_top q L ha
  have htopBit := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  rw [hg, hzero] at htop
  have hcTop : carry q (L - 1) = 1 := by omega
  have hnext := next_overflow_pos q L 1 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub] at hnext
  rw [hc1, hcTop, hzero] at hnext
  exact ⟨hL, hzero, hone, hbound, hc1, hc2, by omega⟩

/-- The third coefficient of the actual first successor cannot be nine.
At source width three the next position is the physical overflow endpoint;
at larger widths its reflected digit gives the strict positive obstruction. -/
theorem overflow_before_small_grammar_next_third_ne_nine (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1)) :
    nextColumns q L 2 ≠ 9 := by
  obtain ⟨hL, hzero, hone, hbound, hc1, hc2, hnextOne⟩ :=
    third_prefix_data q L ha hg hgrammar
  intro hnine
  have hlocal := hgrammar.2.2 2 (by decide) (by omega) hnine
  simp only [Nat.reduceSub, Nat.reduceAdd] at hlocal
  rw [hnextOne] at hlocal
  have hforced : q 1 = 10 ∧ nextColumns q L 3 = 0 := by
    rcases hlocal with hzeroPair | hlargePair
    · omega
    · omega
  obtain ⟨honeTen, hnextThreeZero⟩ := hforced
  have hqTwo := ha.2.2.1 2 (by omega)
  have hhighTwo := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hhighThree := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hreflected := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at hreflected
  have hemit := next_overflow_pos q L 2 ha hg (by decide) (by omega)
  simp only [Nat.reduceSub] at hemit
  rw [hc2, honeTen, hnine] at hemit
  have hsourceCases : q 2 = 8 ∨ q 2 = 17 := by
    have hmod : (10 + carry q (L - 2)) % 10 = carry q (L - 2) := by omega
    rw [hmod] at hemit
    have hbit : carry q (L - 2) = 0 ∨ carry q (L - 2) = 1 := by omega
    rcases hbit with hzeroCarry | honeCarry
    · left
      rw [hzeroCarry] at hemit hreflected
      omega
    · right
      rw [honeCarry] at hemit hreflected
      omega
  by_cases hthree : L = 3
  · subst L
    have hphysical := next_overflow_top q 3 ha hg
    rw [hzero] at hphysical
    omega
  · have hinterior : 3 < L := by omega
    have hemitThree := next_overflow_pos q L 3 ha hg (by decide) hinterior
    simp only [Nat.reduceSub] at hemitThree
    rcases hsourceCases with height | hseventeen
    · rw [height] at hemitThree
      omega
    · rw [hseventeen] at hemitThree
      omega

/-- Let `s = q 1 - 10`. A neutral third source column requires `s ≤ 4`.
For a nonneutral third column, its exact emitted value
`r = s + 1 + base (q 2)` differs from nine and obeys `s + base r ≤ 9`. -/
theorem overflow_before_small_grammar_third (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hgrammar : LocalSmallGrammar (nextColumns q L) (L + 1)) :
    (q 2 = 9 → q 1 - 10 ≤ 4) ∧
      (q 2 ≠ 9 →
        let r := (q 1 - 10) + 1 + base (q 2)
        r ≠ 9 ∧ (q 1 - 10) + base r ≤ 9) := by
  obtain ⟨hL, hzero, hone, hbound, hc1, hc2, hnextOne⟩ :=
    third_prefix_data q L ha hg hgrammar
  have hsBound : q 1 - 10 ≤ 8 := by omega
  have hnextOneNe : nextColumns q L 1 ≠ 9 := by
    rw [hnextOne]
    omega
  have hnextTwoNe := overflow_before_small_grammar_next_third_ne_nine q L ha hg hgrammar
  have hadj := hgrammar.2.1 2 (by decide) (by omega)
    (by simpa only [Nat.reduceSub] using hnextOneNe) hnextTwoNe
  simp only [Nat.reduceSub] at hadj
  rw [hnextOne] at hadj
  have hbaseS : base (q 1 - 10) = q 1 - 10 := by
    simp only [base, kap, if_neg (by omega : ¬ 10 ≤ q 1 - 10),
      Nat.mul_zero, Nat.sub_zero]
  rw [hbaseS] at hadj
  constructor
  · intro hneutral
    have hhigh := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
    have hemit := next_overflow_pos q L 2 ha hg (by decide) (by omega)
    simp only [Nat.reduceSub] at hemit
    rw [hneutral, hc2] at hemit
    have hvalue : nextColumns q L 2 = (q 1 - 10) + carry q (L - 2) := by omega
    have hlow : nextColumns q L 2 ≤ 8 := by omega
    have hbaseNext : base (nextColumns q L 2) = nextColumns q L 2 := by
      simp only [base, kap, if_neg (by omega : ¬ 10 ≤ nextColumns q L 2),
        Nat.mul_zero, Nat.sub_zero]
    rw [hbaseNext, hvalue] at hadj
    omega
  · intro hnon
    let r := (q 1 - 10) + 1 + base (q 2)
    change r ≠ 9 ∧ (q 1 - 10) + base r ≤ 9
    have hkapOne : kap (q 1) = 1 := if_pos hone
    have hbaseOne : base (q 1) = (q 1 - 10) + 1 := by
      rw [base, hkapOne]
      omega
    have hvalue : nextColumns q L 2 = r := by
      dsimp only [r]
      have h := overflow_reset_pair q L 2 ha hg (by decide) (by omega)
        (by simpa only [Nat.reduceSub] using (show q 1 ≠ 9 by omega)) hnon
      simpa only [Nat.reduceSub, hbaseOne] using h
    rw [hvalue] at hnextTwoNe hadj
    exact ⟨hnextTwoNe, hadj⟩

#print axioms Direct196Nongrowth.overflow_before_small_grammar_next_third_ne_nine
#print axioms Direct196Nongrowth.overflow_before_small_grammar_third

end Direct196Nongrowth
