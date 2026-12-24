import P196.Direct196Nongrowth.LocalGrammar

/-!
# Arbitrarily wide full-word preimages with second coefficient eighteen

For every positive k, the complete admissible source is
  [9,18] ++ replicate k 10 ++ [18,9].
Its actual first successor is
  [10,8,10] ++ replicate (k-1) 2 ++ [10,8,10].
The complete successor satisfies LocalSmallGrammar.

This is a sharpness obstruction to excluding q 1 = 18 from the full
Admissible / actual-overflow / successor-grammar hypotheses alone.
It makes no reachability claim for the ordinary orbit starting at 196.
-/

namespace Direct196Nongrowth

set_option Elab.async false
set_option maxHeartbeats 2000000

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

def eighteenSource (k i : Nat) : Nat :=
  if i = 0 ∨ i = k + 3 then 9
  else if i = 1 ∨ i = k + 2 then 18
  else 10

def eighteenSuccessor (k i : Nat) : Nat :=
  if i = 1 ∨ i = k + 3 then 8
  else if i = 0 ∨ i = 2 ∨ i = k + 2 ∨ i = k + 4 then 10
  else 2

private theorem eighteenSource_boundary (k : Nat) :
    eighteenSource k 0 = 9 ∧ eighteenSource k 1 = 18 ∧
    eighteenSource k (k + 2) = 18 ∧ eighteenSource k (k + 3) = 9 := by
  have h1 : ¬ (1 = 0 ∨ 1 = k + 3) := by omega
  have h2 : ¬ (k + 2 = 0 ∨ k + 2 = k + 3) := by omega
  exact ⟨by simp [eighteenSource],
    by simp [eighteenSource, h1],
    by simp [eighteenSource, h2],
    by simp [eighteenSource]⟩

private theorem eighteenSource_center (k i : Nat)
    (hlo : 2 ≤ i) (hhi : i ≤ k + 1) :
    eighteenSource k i = 10 := by
  have h0 : ¬ (i = 0 ∨ i = k + 3) := by omega
  have h1 : ¬ (i = 1 ∨ i = k + 2) := by omega
  simp [eighteenSource, h0, h1]

theorem eighteenSource_admissible (k : Nat) (hk : 1 ≤ k) :
    Admissible (k + 4) (eighteenSource k) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [(eighteenSource_boundary k).1]
    omega
  · intro i _
    unfold eighteenSource
    split
    · omega
    · split <;> omega
  · intro i hi
    have h0 : (i = 0 ∨ i = k + 3) ↔
        (k + 4 - 1 - i = 0 ∨ k + 4 - 1 - i = k + 3) := by omega
    have h1 : (i = 1 ∨ i = k + 2) ↔
        (k + 4 - 1 - i = 1 ∨ k + 4 - 1 - i = k + 2) := by omega
    simp only [eighteenSource, ← h0, ← h1]
  · intro i hi hmid
    have h0 : ¬ (i = 0 ∨ i = k + 3) := by omega
    by_cases h1 : i = 1 ∨ i = k + 2
    · simp [eighteenSource, h0, h1]
    · simp [eighteenSource, h0, h1]

private theorem eighteenSource_carry_middle (k i : Nat) (hk : 1 ≤ k)
    (hlo : 2 ≤ i) (hhi : i < k + 4) :
    carry (eighteenSource k) i = 1 := by
  have ha := eighteenSource_admissible k hk
  have h0 : ¬ (i - 1 = 0 ∨ i - 1 = k + 3) := by omega
  have hq : eighteenSource k (i - 1) = 18 ∨
      eighteenSource k (i - 1) = 10 := by
    by_cases h1 : i - 1 = 1 ∨ i - 1 = k + 2
    · exact Or.inl (by simp [eighteenSource, h0, h1])
    · exact Or.inr (by simp [eighteenSource, h0, h1])
  have he : i - 1 + 1 = i := by omega
  rcases hq with hq | hq
  · have hc := carry_reset (eighteenSource k) (k + 4) 18 (i - 1)
      ha (by omega) hq (by decide)
    simpa [kap, he] using hc
  · have hc := carry_reset (eighteenSource k) (k + 4) 10 (i - 1)
      ha (by omega) hq (by decide)
    simpa [kap, he] using hc

theorem eighteenSource_overflow (k : Nat) (hk : 1 ≤ k) :
    carry (eighteenSource k) (k + 4) = 1 := by
  have hc := eighteenSource_carry_middle k (k + 4 - 1) hk
    (by omega) (by omega)
  rw [carry_top (eighteenSource k) (k + 4)
    (eighteenSource_admissible k hk), (eighteenSource_boundary k).1, hc]
  all_goals decide

/-- The actual carry at every cut of the original full source. -/
theorem eighteenSource_carry (k i : Nat) (hk : 1 ≤ k)
    (hi : i ≤ k + 4) :
    carry (eighteenSource k) i = if i ≤ 1 then 0 else 1 := by
  by_cases h0 : i = 0
  · subst i
    rfl
  by_cases h1 : i = 1
  · subst i
    change (eighteenSource k 0 + 0) / 10 = 0
    rw [(eighteenSource_boundary k).1]
    all_goals decide
  have hlo : 2 ≤ i := by omega
  rw [if_neg (by omega : ¬ i ≤ 1)]
  by_cases ht : i < k + 4
  · exact eighteenSource_carry_middle k i hk hlo ht
  · have he : i = k + 4 := by omega
    subst i
    exact eighteenSource_overflow k hk

private theorem eighteenSuccessor_boundary (k : Nat) (hk : 1 ≤ k) :
    eighteenSuccessor k 0 = 10 ∧ eighteenSuccessor k 1 = 8 ∧
    eighteenSuccessor k 2 = 10 ∧ eighteenSuccessor k (k + 2) = 10 ∧
    eighteenSuccessor k (k + 3) = 8 ∧ eighteenSuccessor k (k + 4) = 10 := by
  have h0 : ¬ (0 = 1 ∨ 0 = k + 3) := by omega
  have h2 : ¬ (2 = 1 ∨ 2 = k + 3) := by omega
  have hn : ¬ (k + 2 = 1 ∨ k + 2 = k + 3) := by omega
  have ht : ¬ (k + 4 = 1 ∨ k + 4 = k + 3) := by omega
  exact ⟨by simp [eighteenSuccessor, h0],
    by simp [eighteenSuccessor],
    by simp [eighteenSuccessor, h2],
    by simp [eighteenSuccessor, hn],
    by simp [eighteenSuccessor],
    by simp [eighteenSuccessor, ht]⟩

/-- Exact equality at every physical coefficient of the first successor. -/
theorem eighteenSource_next (k i : Nat) (hk : 1 ≤ k)
    (hi : i < (k + 4) + 1) :
    nextColumns (eighteenSource k) (k + 4) i = eighteenSuccessor k i := by
  have ha := eighteenSource_admissible k hk
  have hg := eighteenSource_overflow k hk
  obtain ⟨hq0, hq1, hqn, hqt⟩ := eighteenSource_boundary k
  obtain ⟨hp0, hp1, hp2, hpn, hpv, hpt⟩ := eighteenSuccessor_boundary k hk
  have hc1 : carry (eighteenSource k) 1 = 0 := by
    simpa using eighteenSource_carry k 1 hk (by omega)
  have hcm : ∀ j, 2 ≤ j → j ≤ k + 4 →
      carry (eighteenSource k) j = 1 := by
    intro j hj hj'
    rw [eighteenSource_carry k j hk hj', if_neg (by omega)]
  by_cases h0 : i = 0
  · subst i
    rw [next_overflow_zero _ _ ha hg, hq0, hp0]
  by_cases ht : i = k + 4
  · subst i
    rw [next_overflow_top _ _ ha hg, hq0, hpt]
  by_cases h1 : i = 1
  · subst i
    rw [next_overflow_pos _ _ _ ha hg (by omega) (by omega)]
    have hm : k + 4 - 1 = k + 3 := by omega
    simp [hm, hq0, hq1, hc1, hcm (k + 3) (by omega) (by omega), hp1]
  by_cases hv : i = k + 3
  · subst i
    rw [next_overflow_pos _ _ _ ha hg (by omega) (by omega)]
    have hm : k + 3 - 1 = k + 2 := by omega
    have hb : k + 4 - (k + 3) = 1 := by omega
    simp [hm, hb, hqt, hqn, hc1, hcm (k + 3) (by omega) (by omega), hpv]
  by_cases h2 : i = 2
  · subst i
    rw [next_overflow_pos _ _ _ ha hg (by omega) (by omega)]
    have hb : k + 4 - 2 = k + 2 := by omega
    have hq2 := eighteenSource_center k 2 (by omega) (by omega)
    simp [hb, hq2, hq1, hcm 2 (by omega) (by omega),
      hcm (k + 2) (by omega) (by omega), hp2]
  by_cases hn : i = k + 2
  · subst i
    rw [next_overflow_pos _ _ _ ha hg (by omega) (by omega)]
    have hm : k + 2 - 1 = k + 1 := by omega
    have hb : k + 4 - (k + 2) = 2 := by omega
    have hqc := eighteenSource_center k (k + 1) (by omega) (by omega)
    simp [hm, hb, hqn, hqc, hcm (k + 2) (by omega) (by omega),
      hcm 2 (by omega) (by omega), hpn]
  have hqi := eighteenSource_center k i (by omega) (by omega)
  have hqm := eighteenSource_center k (i - 1) (by omega) (by omega)
  have hci := hcm i (by omega) (by omega)
  have hcr := hcm (k + 4 - i) (by omega) (by omega)
  have hp8 : ¬ (i = 1 ∨ i = k + 3) := by omega
  have hp10 : ¬ (i = 0 ∨ i = 2 ∨ i = k + 2 ∨ i = k + 4) := by omega
  rw [next_overflow_pos _ _ _ ha hg (by omega) (by omega)]
  simp [hqi, hqm, hci, hcr, eighteenSuccessor, hp8, hp10]

private theorem eighteenSuccessor_ne_nine (k i : Nat) :
    eighteenSuccessor k i ≠ 9 := by
  unfold eighteenSuccessor
  split
  · decide
  · split <;> decide

private theorem eighteenSuccessor_base_le_two (k i : Nat)
    (h8 : ¬ (i = 1 ∨ i = k + 3)) :
    base (eighteenSuccessor k i) ≤ 2 := by
  unfold eighteenSuccessor
  rw [if_neg h8]
  split <;> decide

private theorem eighteenSuccessor_grammar (k : Nat) (hk : 1 ≤ k) :
    LocalSmallGrammar (eighteenSuccessor k) ((k + 4) + 1) := by
  obtain ⟨hp0, hp1, hp2, hpn, hpv, hpt⟩ := eighteenSuccessor_boundary k hk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hp0] using (Nat.le_refl 10)
  · intro i hi0 hiL _ _
    by_cases h1 : i = 1
    · subst i
      simp [hp0, hp1, base, kap]
    by_cases h2 : i = 2
    · subst i
      simp [hp1, hp2, base, kap]
    by_cases hv : i = k + 3
    · subst i
      have hm : k + 3 - 1 = k + 2 := by omega
      simp [hm, hpn, hpv, base, kap]
    by_cases ht : i = k + 4
    · subst i
      have hm : k + 4 - 1 = k + 3 := by omega
      simp [hm, hpv, hpt, base, kap]
    have hl := eighteenSuccessor_base_le_two k (i - 1) (by omega)
    have hr := eighteenSuccessor_base_le_two k i (by omega)
    omega
  · intro i _ _ h9
    exact False.elim (eighteenSuccessor_ne_nine k i h9)

/-- Full actual-successor grammar, with no unmentioned interior hypothesis. -/
theorem eighteenSource_grammar (k : Nat) (hk : 1 ≤ k) :
    LocalSmallGrammar (nextColumns (eighteenSource k) (k + 4)) ((k + 4) + 1) := by
  have hp := eighteenSuccessor_grammar k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [eighteenSource_next k 0 hk (by omega)]
    exact hp.1
  · intro i hi0 hiL _ _
    rw [eighteenSource_next k (i - 1) hk (by omega),
      eighteenSource_next k i hk hiL]
    exact hp.2.1 i hi0 hiL
      (eighteenSuccessor_ne_nine k (i - 1)) (eighteenSuccessor_ne_nine k i)
  · intro i hi0 hiL h9
    rw [eighteenSource_next k i hk (by omega)] at h9
    exact False.elim (eighteenSuccessor_ne_nine k i h9)

/-- Original canonical decimal realizations exist at every family width. -/
theorem eighteenSource_realizable (k : Nat) (hk : 1 ≤ k) :
    ∃ n d, 0 < n ∧ Canonical n d (k + 4) ∧
      ∀ i, i < k + 4 → columnSum d (k + 4) i = eighteenSource k i := by
  have ha := eighteenSource_admissible k hk
  exact valid_word_realizable (eighteenSource k) (k + 4)
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2

/-- No finite width bound eliminates eighteen from this full 110 grammar source. -/
theorem arbitrarily_wide_eighteen_preimages (B : Nat) :
    ∃ L q, B ≤ L ∧ Admissible L q ∧ q 0 = 9 ∧ q 1 = 18 ∧
      carry q L = 1 ∧ LocalSmallGrammar (nextColumns q L) (L + 1) := by
  refine ⟨(B + 1) + 4, eighteenSource (B + 1), by omega,
    eighteenSource_admissible (B + 1) (by omega),
    (eighteenSource_boundary (B + 1)).1,
    (eighteenSource_boundary (B + 1)).2.1,
    eighteenSource_overflow (B + 1) (by omega),
    eighteenSource_grammar (B + 1) (by omega)⟩

#print axioms eighteenSource_admissible
#print axioms eighteenSource_overflow
#print axioms eighteenSource_carry
#print axioms eighteenSource_next
#print axioms eighteenSource_grammar
#print axioms eighteenSource_realizable
#print axioms arbitrarily_wide_eighteen_preimages

end Direct196Nongrowth
