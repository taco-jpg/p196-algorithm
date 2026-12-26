import P196.Drafts.Agent103ResidualFiveFibers.ResidualFiveFibers

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
Three genuine positive ordinary predecessors, the aligned actual196 phase
residues22,44,88,77, and no previous palindrome are jointly compatible with
the original residual-five fiber. This explicit33-cell source reaches
fiber15 after three ordinary steps and its first palindrome at time5.

The six least-significant-first digit lists are literal canonical words.
Every ordinary edge uses the original step_natValue theorem; membership
uses mem_numericFiber_digits, without inverse enumeration or a new decoder.
The widths are33,33,34,34,34,34. The first four residues agree with the
phase window13783,52514,94039,187088 modulo99. The source is divisible by11.

This is a counterexample to that weakened finite-history/residue filter.
No actual196 reachability, complete carry-word equality, unbounded genuine
ancestry, or statement about the separate r=0 case is asserted.
-/

namespace P196.CausalPastResidualFiveThreePastResidues

open DecimalDigits Lychrel196 Agent101

private def sourceDigits : List Nat := [0,0,0,0,3,0,0,0,0,0,3,0,0,0,0,0,6,9,4,7,4,9,9,9,4,7,4,9,9,9,4,7,5]
private def firstDigits : List Nat := [5,7,4,9,2,0,5,7,4,9,2,0,5,7,4,9,2,0,5,7,4,9,2,0,5,7,4,9,2,0,5,7,5]
private def secondDigits : List Nat := [0,5,0,0,5,9,9,4,0,0,5,9,9,4,0,0,5,9,9,4,0,0,5,9,9,4,0,0,5,9,9,4,1,1]
private def thirdDigits : List Nat := [1,6,4,9,4,5,0,5,4,9,4,5,0,5,4,9,4,5,0,5,4,9,4,5,0,5,4,9,4,5,0,5,6,1]
private def fourthDigits : List Nat := [2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3]
private def fifthDigits : List Nat := [5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5]

def witness : Nat := natValue sourceDigits

private theorem source_canonical : canonicalDigits sourceDigits := by
  unfold canonicalDigits digitsBounded
  decide
private theorem first_canonical : canonicalDigits firstDigits := by
  unfold canonicalDigits digitsBounded
  decide
private theorem second_canonical : canonicalDigits secondDigits := by
  unfold canonicalDigits digitsBounded
  decide
private theorem third_canonical : canonicalDigits thirdDigits := by
  unfold canonicalDigits digitsBounded
  decide
private theorem fourth_canonical : canonicalDigits fourthDigits := by
  unfold canonicalDigits digitsBounded
  decide
private theorem fifth_canonical : canonicalDigits fifthDigits := by
  unfold canonicalDigits digitsBounded
  decide

private theorem source_step :
    step (natValue sourceDigits) = natValue firstDigits := by
  rw [step_natValue sourceDigits source_canonical]
  decide

private theorem first_step :
    step (natValue firstDigits) = natValue secondDigits := by
  rw [step_natValue firstDigits first_canonical]
  decide

private theorem second_step :
    step (natValue secondDigits) = natValue thirdDigits := by
  rw [step_natValue secondDigits second_canonical]
  decide

private theorem third_step :
    step (natValue thirdDigits) = natValue fourthDigits := by
  rw [step_natValue thirdDigits third_canonical]
  decide

private theorem fourth_step :
    step (natValue fourthDigits) = natValue fifthDigits := by
  rw [step_natValue fourthDigits fourth_canonical]
  decide

private theorem third_residual :
    natValue thirdDigits ∈ Agent103.ResidualFiveFibers.fiber 15 := by
  change natValue thirdDigits ∈
    numericFiber (Agent103.ResidualFiveFibers.half 15) none
  apply (mem_numericFiber_digits _ _ _).mpr
  refine ⟨thirdDigits, third_canonical, ?_, rfl⟩
  decide

private theorem not_palindrome_at (ds : List Nat)
    (hd : canonicalDigits ds) (i : Nat) (hi : i < ds.length)
    (hne : digitFn ds i ≠ digitFn ds (ds.length - 1 - i)) :
    ¬ Palindrome (natValue ds) := by
  have hc := (canonicalDigits_iff ds).mp hd
  intro hp
  exact hne (((palindrome_value_iff (digitFn ds) ds.length
    hc.2.1 (Or.inr hc.2.2.1)).mp hp) i hi)

private theorem source_not_palindrome :
    ¬ Palindrome (natValue sourceDigits) :=
  not_palindrome_at sourceDigits source_canonical 0 (by decide) (by decide)

private theorem first_not_palindrome :
    ¬ Palindrome (natValue firstDigits) :=
  not_palindrome_at firstDigits first_canonical 2 (by decide) (by decide)

private theorem second_not_palindrome :
    ¬ Palindrome (natValue secondDigits) :=
  not_palindrome_at secondDigits second_canonical 0 (by decide) (by decide)

private theorem third_not_palindrome :
    ¬ Palindrome (natValue thirdDigits) :=
  not_palindrome_at thirdDigits third_canonical 2 (by decide) (by decide)

private theorem fourth_not_palindrome :
    ¬ Palindrome (natValue fourthDigits) :=
  not_palindrome_at fourthDigits fourth_canonical 0 (by decide) (by decide)

private theorem fifth_palindrome :
    Palindrome (natValue fifthDigits) := by
  have hc := (canonicalDigits_iff fifthDigits).mp fifth_canonical
  apply (palindrome_value_iff (digitFn fifthDigits) fifthDigits.length
    hc.2.1 (Or.inr hc.2.2.1)).mpr
  have hsym : ∀ i : Fin fifthDigits.length,
      digitFn fifthDigits i.val =
        digitFn fifthDigits (fifthDigits.length - 1 - i.val) := by
    decide
  intro i hi
  exact hsym ⟨i, hi⟩

/-- The exact33/34-cell ordinary chain realizes the aligned four residues,
with its third successor in the existing residual-five fiber15. -/
theorem witness_aligned_three_past_profile :
    0 < witness ∧
      (witness, step witness, step (step witness), step (step (step witness))) =
        (574999474999474960000030000030000, 575029475029475029475029475029475,
         1149950049950049950049950049950050, 1650549450549450549450549450549461) ∧
      decimalWidth witness 33 ∧
      decimalWidth (step witness) 33 ∧
      decimalWidth (step (step witness)) 34 ∧
      decimalWidth (step (step (step witness))) 34 ∧
      (witness % 99, step witness % 99, step (step witness) % 99,
        step (step (step witness)) % 99) = (22,44,88,77) ∧
      step (step (step witness)) ∈ Agent103.ResidualFiveFibers.fiber 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · simp only [witness, source_step, first_step, second_step] <;> decide
  · unfold decimalWidth; decide
  · simp only [decimalWidth, witness, source_step] <;> decide
  · simp only [decimalWidth, witness, source_step, first_step] <;> decide
  · simp only [decimalWidth, witness, source_step, first_step, second_step] <;> decide
  · simp only [witness, source_step, first_step, second_step] <;> decide
  · simpa only [witness, source_step, first_step, second_step] using third_residual

/-- The complete chain has no earlier palindrome, including all three
predecessors of its residual member. The first palindrome occurs at time5. -/
theorem witness_first_palindrome_at_five :
    (∀ j : Nat, j < 5 → ¬ Palindrome (orbit witness j)) ∧
      orbit witness 4 = 33 * 10 ^ 32 + 22 ∧
      orbit witness 5 = 55 * 10 ^ 32 + 55 ∧
      Palindrome (orbit witness 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact source_not_palindrome
    · simpa only [orbit, witness, source_step] using first_not_palindrome
    · simpa only [orbit, witness, source_step, first_step] using
        second_not_palindrome
    · simpa only [orbit, witness, source_step, first_step, second_step] using
        third_not_palindrome
    · simpa only [orbit, witness, source_step, first_step, second_step,
        third_step] using fourth_not_palindrome
  · simp only [orbit, witness, source_step, first_step, second_step, third_step] <;>
      decide
  · simp only [orbit, witness, source_step, first_step, second_step,
      third_step, fourth_step] <;> decide
  · simpa only [orbit, witness, source_step, first_step, second_step,
      third_step, fourth_step] using fifth_palindrome

/-- Three genuine positive past steps, the four aligned residues and the
absence of an earlier palindrome do not exclude the original residual fiber. -/
theorem aligned_three_past_filter_does_not_exclude_residual_five :
    ¬ (∀ r p : Nat, 0 < p →
      (p % 99, step p % 99, step (step p) % 99,
        step (step (step p)) % 99) = (22,44,88,77) →
      (∀ j : Nat, j < 5 → ¬ Palindrome (orbit p j)) →
      step (step (step p)) ∉ Agent103.ResidualFiveFibers.fiber r) := by
  intro h
  obtain ⟨hp, _, _, _, _, _, hres, hf⟩ := witness_aligned_three_past_profile
  exact h 15 witness hp hres witness_first_palindrome_at_five.1 hf

#print axioms witness_aligned_three_past_profile
#print axioms witness_first_palindrome_at_five
#print axioms aligned_three_past_filter_does_not_exclude_residual_five

end P196.CausalPastResidualFiveThreePastResidues
