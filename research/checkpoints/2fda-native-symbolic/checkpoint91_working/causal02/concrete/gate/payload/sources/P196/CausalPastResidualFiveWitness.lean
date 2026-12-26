import P196.Drafts.Agent103ResidualFiveFibers.ResidualFiveFibers

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A concrete limitation of a two-predecessor residual-five filter.
The source below is a canonical ninety-nine-digit integer. The source and
its two actual successors have the same residues modulo99 as orbit196 at times5,6,7,
and the second successor belongs to the existing residual-five fiber48.
Its first palindrome is at time4.

The digits come from eight repetitions of one explicit six-column carry
cycle. No inverse search is evaluated. This does not place the source on
the orbit of196, and it asserts no collision of complete past carry words.
-/

namespace P196.CausalPastResidualFiveWitness

open DecimalDigits Lychrel196 Agent101

/-- All displayed lists use the original least-significant-first convention. -/
private def sourceDigits : List Nat :=
  [9] ++ (List.replicate 8 [9,9,9,4,9,9]).flatten ++ [7] ++
    ([1] ++ (List.replicate 8 [5,0,0,0,0,0]).flatten).reverse

private def firstDigits : List Nat :=
  [0,5,0,0,5,9,9] ++
    (List.replicate 7 [4,0,0,5,9,9]).flatten ++ [4] ++
    (List.replicate 8 [0,0,5,9,9,4]).flatten ++ [1,1]

private def secondDigits : List Nat :=
  [1,6] ++ (List.replicate 16 [4,9,4,5,0,5]).flatten ++ [6,1]

private def thirdDigits : List Nat :=
  [2,2] ++ List.replicate 96 0 ++ [3,3]

private def fourthDigits : List Nat :=
  [5,5] ++ List.replicate 96 0 ++ [5,5]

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

private theorem source_length : sourceDigits.length = 99 := by decide

/-- The first coefficient word is the symmetric word with low half
10 followed by eight copies of[14,9,9,4,9,9], and center14. -/
private theorem source_pair_word :
    digitPairSums sourceDigits =
      coefficientWord
        ([10] ++ (List.replicate 8 [14,9,9,4,9,9]).flatten) (some 14) := by
  decide

private theorem source_step :
    step (natValue sourceDigits) = natValue firstDigits := by
  rw [step_natValue sourceDigits source_canonical, source_pair_word]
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

private theorem second_residual :
    natValue secondDigits ∈ Agent103.ResidualFiveFibers.fiber 48 := by
  change natValue secondDigits ∈
    numericFiber (Agent103.ResidualFiveFibers.half 48) none
  apply (mem_numericFiber_digits _ _ _).mpr
  refine ⟨secondDigits, second_canonical, ?_, rfl⟩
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
  not_palindrome_at firstDigits first_canonical 0 (by decide) (by decide)

private theorem second_not_palindrome :
    ¬ Palindrome (natValue secondDigits) :=
  not_palindrome_at secondDigits second_canonical 2 (by decide) (by decide)

private theorem third_not_palindrome :
    ¬ Palindrome (natValue thirdDigits) :=
  not_palindrome_at thirdDigits third_canonical 0 (by decide) (by decide)

private theorem fourth_palindrome :
    Palindrome (natValue fourthDigits) := by
  have hc := (canonicalDigits_iff fourthDigits).mp fourth_canonical
  apply (palindrome_value_iff (digitFn fourthDigits) fourthDigits.length
    hc.2.1 (Or.inr hc.2.2.1)).mpr
  have hsym : ∀ i : Fin fourthDigits.length,
      digitFn fourthDigits i.val =
        digitFn fourthDigits (fourthDigits.length - 1 - i.val) := by
    decide
  intro i hi
  exact hsym ⟨i, hi⟩

private theorem source_residue : natValue sourceDigits % 99 = 44 := by decide
private theorem first_residue : natValue firstDigits % 99 = 88 := by decide
private theorem second_residue : natValue secondDigits % 99 = 77 := by decide

private theorem seed_residue_five : orbit 196 5 % 99 = 44 := by decide
private theorem seed_residue_six : orbit 196 6 % 99 = 88 := by decide
private theorem seed_residue_seven : orbit 196 7 % 99 = 77 := by decide

/-- Two genuine predecessor steps and three actual-seed residue values
are compatible with membership in the residual-five fiber. This is not
an equality to any iterate of196. -/
theorem witness_residual_and_seed_residues :
    0 < witness ∧ decimalWidth witness 99 ∧
      (∀ j : Fin 3, orbit witness j.val % 99 =
        orbit 196 (j.val + 5) % 99) ∧
      step (step witness) ∈ Agent103.ResidualFiveFibers.fiber 48 := by
  have hc := (canonicalDigits_iff sourceDigits).mp source_canonical
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact value_positive (digitFn sourceDigits) sourceDigits.length hc.1 hc.2.2.1
  · have hw := canonical_decimalWidth _ _ _ hc
    simpa only [source_length] using hw
  · intro j
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h0 | h1 | h2
    · rw [h0]
      change natValue sourceDigits % 99 = orbit 196 5 % 99
      exact source_residue.trans seed_residue_five.symm
    · rw [h1]
      change step (natValue sourceDigits) % 99 = orbit 196 6 % 99
      rw [source_step]
      exact first_residue.trans seed_residue_six.symm
    · rw [h2]
      change step (step (natValue sourceDigits)) % 99 = orbit 196 7 % 99
      rw [source_step, first_step]
      exact second_residue.trans seed_residue_seven.symm
  · change step (step (natValue sourceDigits)) ∈ _
    rw [source_step, first_step]
    exact second_residual

/-- All four prior states, including both predecessors of the residual
member, are nonpalindromic. The first palindrome occurs exactly at time4. -/
theorem witness_first_palindrome_at_four :
    (∀ j : Nat, j < 4 → ¬ Palindrome (orbit witness j)) ∧
      Palindrome (orbit witness 4) := by
  constructor
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact source_not_palindrome
    · simpa only [orbit, witness, source_step] using first_not_palindrome
    · simpa only [orbit, witness, source_step, first_step] using
        second_not_palindrome
    · simpa only [orbit, witness, source_step, first_step, second_step] using
        third_not_palindrome
  · simpa only [orbit, witness, source_step, first_step, second_step, third_step]
      using fourth_palindrome

#print axioms witness_residual_and_seed_residues
#print axioms witness_first_palindrome_at_four

end P196.CausalPastResidualFiveWitness
