import P196.Foundations.LychrelDigitSums

/-!
Forward carry completion of the physical source prefix (9,9,10,9).
For every complete admissible source with these first four coefficients,
the actual terminal carry is one and the next four coefficients are
(10,9,0,b), where b is the actual inward carry at L-4.
Only the existing foundation is imported. The separate backward
predecessor classification is neither imported nor reproved.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion
open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Exact actual output, retaining the supplied source's inward carry. -/
theorem source_prefix_output (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9) :
    carry q L = 1 ∧ nextWidth q L = L+1 ∧
    nextColumns q L 0 = 10 ∧ nextColumns q L 1 = 9 ∧
    nextColumns q L 2 = 0 ∧
    nextColumns q L 3 = carry q (L-4) := by
  have hb := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hc0 : carry q 0 = 0 := rfl
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have ht3 := folded_carry_transition q L 3 (by omega) ha.2.2.2.1
  simp only [Nat.sub_zero] at ht0
  rw [show L-1-1 = L-2 by omega] at ht1
  rw [show L-1-2 = L-3 by omega] at ht2
  rw [show L-1-3 = L-4 by omega] at ht3
  have hb3 : carry q (L-3) = carry q (L-4) := by omega
  have hb2 : carry q (L-2) = 1 := by omega
  have hb1 : carry q (L-1) = 1 := by omega
  have hg : carry q L = 1 := by omega
  have hl1 : carry q 1 = 0 := by simp [carry, h0]
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 1 := by simp [carry, h0, h1, h2]
  have hl4 : carry q 4 = 1 := by simp [carry, h0, h1, h2, h3]
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have hd2 := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero] at hd0
  rw [show L-1-1 = L-2 by omega] at hd1
  rw [show L-1-2 = L-3 by omega] at hd2
  change extended q L (L-1) = (q 0 + carry q (L-1)) % 10 at hd0
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  change extended q L (L-3) = (q 2 + carry q (L-3)) % 10 at hd2
  have he0 := next_column_overflow_outer q L ha.1 hg
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  have he3 := folded_emission_overflow q L 3 (by omega) hg
  have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
  refine ⟨hg, hw, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The complete physical zero-prefix iff, with the actual inward carry. -/
theorem source_prefix_zero_gap_iff (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9) :
    (4 ≤ nextWidth q L ∧
      nextColumns q L 0 = 10 ∧ nextColumns q L 1 = 9 ∧
      nextColumns q L 2 = 0 ∧ nextColumns q L 3 = 0) ↔
    carry q (L-4) = 0 := by
  obtain ⟨hg, hw, ho0, ho1, ho2, ho3⟩ :=
    source_prefix_output q L ha hL h0 h1 h2 h3
  constructor
  · rintro ⟨_, _, _, _, hz⟩
    exact ho3.symm.trans hz
  · intro hin
    exact ⟨by omega, ho0, ho1, ho2, ho3.trans hin⟩


/-- The same inward-zero source forces an actual fourth successor
coefficient at least nine; the exact coefficient is retained. -/
theorem source_prefix_fourth_of_inward_zero
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hin : carry q (L-4) = 0) :
    5 ≤ L ∧
    nextColumns q L 4 = 9 + (q 4 + 1) % 10 ∧
    9 ≤ nextColumns q L 4 := by
  have hn4 : L ≠ 4 := by
    intro hw
    have hs := ha.2.2.2.1 1 (by omega)
    have he : q 1 = q 2 := by simpa only [hw] using hs
    omega
  have h4 : 4 < L := by omega
  obtain ⟨hg, _, _, _, _, _⟩ :=
    source_prefix_output q L ha hL h0 h1 h2 h3
  have hc4 : carry q 4 = 1 := by simp [carry, h0, h1, h2, h3]
  have hd := folded_delay_update q L 3 (by omega) ha.2.2.2.1
  rw [show L-1-3 = L-4 by omega] at hd
  change extended q L (L-4) = (q 3 + carry q (L-4)) % 10 at hd
  have hd9 : extended q L (L-4) = 9 := by
    simpa [h3, hin] using hd
  have he := folded_emission_overflow q L 4 h4 hg
  rw [hc4, hd9] at he
  refine ⟨by omega, ?_, ?_⟩ <;> omega

#print axioms source_prefix_output
#print axioms source_prefix_zero_gap_iff
#print axioms source_prefix_fourth_of_inward_zero
end P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion
