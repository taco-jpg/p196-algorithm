import P196.Foundations.LychrelDigitSums

/-!
Exact actual counterexamples to ancestral paired-column positivity, including
the version that assumes every antecedent is nonpalindromic.  These witnesses
land at regular targets in three ordinary additions.  They are not claimed to
lie on the orbit of 196 and do not settle its Lychrel conjecture.
-/
namespace X07AdaptiveZeros.BackwardZeroWitness
open DecimalDigits Lychrel196

def small : Nat := 90999990909
def smallDigits (i : Nat) : Nat := ([9,0,9,0,9,9,9,9,9,0,9] : List Nat).getD i 0

theorem small_canonical : Canonical small smallDigits 11 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin 11, smallDigits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

theorem small_paired_row :
    (List.range 11).map (columnSum smallDigits 11)=[18,0,18,9,18,18,18,9,18,0,18] := by decide

theorem small_step_chain :
    step small=181909990818 ∧
    step 181909990818=1000009899999 ∧
    step 1000009899999=11*10^5*(10^7-1) := by decide

theorem small_three_steps : orbit small 3=11*10^5*(10^7-1) := by
  change step (step (step small))=_
  rw [small_step_chain.1,small_step_chain.2.1,small_step_chain.2.2]

theorem small_nonpalindromic_antecedents :
    ∀ t, t<3 → ¬Palindrome (orbit small t) := by
  have hf : ∀ t : Fin 3, ¬Palindrome (orbit small t.val) := by decide
  intro t ht
  exact hf ⟨t,ht⟩

theorem small_zero_paired_column : columnSum smallDigits 11 1=0 := by decide

def large : Nat := 9099999999999090909090909099909090909090909090909090909
def largeDigits (i : Nat) : Nat := ([9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,9,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,9,9,9,9,9,9,9,9,9,9,0,9] : List Nat).getD i 0

theorem large_canonical : Canonical large largeDigits 55 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin 55, largeDigits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

theorem large_paired_row :
    (List.range 55).map (columnSum largeDigits 55)=[18,0,18,9,18,9,18,9,18,9,18,9,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,18,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,9,18,9,18,9,18,9,18,9,18,0,18] := by decide

theorem large_step_chain :
    step large=18190909090908181818181818199818181818181819090909090818 ∧
    step 18190909090908181818181818199818181818181819090909090818=100000000000000000000000000098999999999999999999999999999 ∧
    step 100000000000000000000000000098999999999999999999999999999=11*10^27*(10^29-1) := by decide

theorem large_three_steps : orbit large 3=11*10^27*(10^29-1) := by
  change step (step (step large))=_
  rw [large_step_chain.1,large_step_chain.2.1,large_step_chain.2.2]

theorem large_nonpalindromic_antecedents :
    ∀ t, t<3 → ¬Palindrome (orbit large t) := by
  have hf : ∀ t : Fin 3, ¬Palindrome (orbit large t.val) := by decide
  intro t ht
  exact hf ⟨t,ht⟩

theorem large_zero_paired_column : columnSum largeDigits 55 1=0 := by decide

/-- The strengthened large witness also respects the divisibility
invariant already satisfied by ordinary regular-family orbits. -/
theorem large_divisible99_antecedents :
    ∀ t, t<3 → orbit large t%99=0 := by
  have hf : ∀ t : Fin 3, orbit large t.val%99=0 := by decide
  intro t ht
  exact hf ⟨t,ht⟩

/-- Even requiring a large regular target and nonpalindromic antecedents
does not make positivity backward-closed.  The zero belongs to actual
canonical decimal digits, not to an independently controlled relaxation. -/
theorem not_nonpal_backward_positive :
    ¬(∀ (n L s m : Nat) (d : Nat → Nat),
      Canonical n d L → 20≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t)) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hz := h large 55 27 3 largeDigits large_canonical (by decide) (by decide)
    large_nonpalindromic_antecedents large_three_steps 1 (by decide)
  rw [large_zero_paired_column] at hz
  omega

/-- Requiring divisibility by ninety-nine throughout the nonpalindromic
antecedent segment still does not restore the failed positivity invariant. -/
theorem not_nonpal_multiple99_backward_positive :
    ¬(∀ (n L s m : Nat) (d : Nat → Nat),
      Canonical n d L → 20≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t)) →
      (∀ t, t<m → orbit n t%99=0) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hz := h large 55 27 3 largeDigits large_canonical (by decide) (by decide)
    large_nonpalindromic_antecedents large_divisible99_antecedents
    large_three_steps 1 (by decide)
  rw [large_zero_paired_column] at hz
  omega

#print axioms small_canonical
#print axioms small_paired_row
#print axioms small_step_chain
#print axioms small_three_steps
#print axioms small_nonpalindromic_antecedents
#print axioms small_zero_paired_column
#print axioms large_canonical
#print axioms large_paired_row
#print axioms large_step_chain
#print axioms large_three_steps
#print axioms large_nonpalindromic_antecedents
#print axioms large_zero_paired_column
#print axioms large_divisible99_antecedents
#print axioms not_nonpal_backward_positive
#print axioms not_nonpal_multiple99_backward_positive
end X07AdaptiveZeros.BackwardZeroWitness
