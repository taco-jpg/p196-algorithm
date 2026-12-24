import P196.Foundations.LychrelDigitSums

/-!
An ordinary image with an actual zero paired column reaches N_35 in three
further additions.  Its genuine predecessor and all three antecedents are
nonpalindromic multiples of ninety-nine.  Thus requiring a zero ancestor to
have a preceding ordinary step does not repair blanket backward positivity.

The earlier BackwardZeroWitness counterexample is reused as prior work,
not reproved.  This is a new explicit image witness.  No membership in the
orbit of 196, regular-family source, or P196 verdict is asserted.
-/
namespace X07AdaptiveZeros.BackwardImageZeroWitness
open DecimalDigits Lychrel196

set_option maxRecDepth 10000

def before : Nat := 90498999999999999999999999999999999990909090909090909090909090909501000
def beforeDigits (i : Nat) : Nat := ([0,0,0,1,0,5,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,8,9,4,0,9] : List Nat).getD i 0

theorem before_canonical : Canonical before beforeDigits 71 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin 71, beforeDigits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

def image : Nat := 90509590909090909090909090909090909990909090909090909090909090909490409
def imageDigits (i : Nat) : Nat := ([9,0,4,0,9,4,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,9,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,5,9,0,5,0,9] : List Nat).getD i 0

theorem image_canonical : Canonical image imageDigits 71 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin 71, imageDigits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

theorem paired_rows :
    (List.range 71).map (columnSum beforeDigits 71)=[9,0,4,10,8,14,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,18,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,9,18,14,8,10,4,0,9] ∧
    (List.range 71).map (columnSum imageDigits 71)=[18,0,9,0,18,9,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,18,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,9,18,0,9,0,18] := by decide

theorem step_chain :
    step before=image ∧
    step image=180919081818181818181818181818181819981818181818181818181818181819080918 ∧
    step 180919081818181818181818181818181819981818181818181818181818181819080918=1000000000000000000000000000000000009899999999999999999999999999999999999 ∧
    step 1000000000000000000000000000000000009899999999999999999999999999999999999=11*10^35*(10^37-1) := by decide

theorem four_steps : orbit before 4=11*10^35*(10^37-1) := by
  change step (step (step (step before)))=_
  rw [step_chain.1,step_chain.2.1,step_chain.2.2.1,step_chain.2.2.2]

theorem image_three_steps : orbit image 3=11*10^35*(10^37-1) := by
  rw [←step_chain.1,orbit_from_step]
  exact four_steps

theorem zeros_before_and_after :
    columnSum beforeDigits 71 1=0 ∧ columnSum imageDigits 71 1=0 := by decide

theorem all_four_antecedents :
    ∀ t, t<4 → ¬Palindrome (orbit before t) ∧ orbit before t%99=0 := by
  have hf : ∀ t : Fin 4,
      ¬Palindrome (orbit before t.val) ∧ orbit before t.val%99=0 := by decide
  intro t ht
  exact hf ⟨t,ht⟩

theorem image_antecedents :
    ∀ t, t<3 → ¬Palindrome (orbit image t) ∧ orbit image t%99=0 := by
  intro t ht
  simpa only [←step_chain.1,orbit_from_step] using
    all_four_antecedents (t+1) (by omega)

/-- Positivity is not backward-closed even inside the ordinary image,
with a nonpalindromic divisible-by-99 predecessor and antecedent segment. -/
theorem not_image_backward_positive :
    ¬(∀ (x n L s m : Nat) (d : Nat → Nat),
      0<x → ¬Palindrome x → x%99=0 → n=step x →
      Canonical n d L → 27≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t) ∧ orbit n t%99=0) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hbefore := all_four_antecedents 0 (by decide)
  have hz := h before image 71 35 3 imageDigits (by decide)
    hbefore.1 hbefore.2 step_chain.1.symm image_canonical
    (by decide) (by decide) image_antecedents image_three_steps 1 (by decide)
  rw [zeros_before_and_after.2] at hz
  omega

#print axioms before_canonical
#print axioms image_canonical
#print axioms paired_rows
#print axioms step_chain
#print axioms four_steps
#print axioms image_three_steps
#print axioms zeros_before_and_after
#print axioms all_four_antecedents
#print axioms image_antecedents
#print axioms not_image_backward_positive
end X07AdaptiveZeros.BackwardImageZeroWitness
