import P196.X07AdaptiveZeros.BackwardImageZeroWitness

/-!
A zero-containing third predecessor of N_35 is an ordinary SECOND image.
All five antecedents are nonpalindromic multiples of ninety-nine.
The final target equality is reused from BackwardImageZeroWitness.
The complete-word inverse product used to discover this witness is saved
separately as computational evidence, not as an assumed theorem.
No orbit from 196 or a regular-family source is asserted.
-/
namespace X07AdaptiveZeros.BackwardSecondImageZeroWitness
open DecimalDigits Lychrel196
set_option maxRecDepth 20000

def before : Nat := 49193939393939393939393939393939899995080606060606060606060606060606010
def firstImage : Nat := 50254545454545454545454545454547959994974545454545454545454545454545204
def image : Nat := 90509090909090909090909090909095909990949090909090909090909090909090409
def beforeDigits (i : Nat) : Nat :=
  ([0,1,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,8,0,5,9,9,9,9,8,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,3,9,1,9,4] : List Nat).getD i 0
def imageDigits (i : Nat) : Nat :=
  ([9,0,4,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,4,9,0,9,9,9,0,9,5,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,9,0,5,0,9] : List Nat).getD i 0

theorem before_canonical : Canonical before beforeDigits 71 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin 71, beforeDigits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

theorem image_canonical : Canonical image imageDigits 71 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin 71, imageDigits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

theorem paired_rows :
    (List.range 71).map (columnSum beforeDigits 71)=[4,10,1,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,17,8,14,18,18,18,14,8,17,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,3,15,1,10,4] ∧
    (List.range 71).map (columnSum imageDigits 71)=[18,0,9,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,9,18,0,18,18,18,0,18,9,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,18,0,9,0,18] := by decide

theorem step_chain :
    step before=firstImage ∧
    step firstImage=image ∧
    step image=180918181818181818181818181818190819981908181818181818181818181818180918 ∧
    step 180918181818181818181818181818190819981908181818181818181818181818180918=1000000000000000000000000000000000009899999999999999999999999999999999999 := by decide

theorem image_is_second_image : image=step (step before) := by
  rw [step_chain.1,step_chain.2.1]

theorem five_steps : orbit before 5=11*10^35*(10^37-1) := by
  change step (step (step (step (step before))))=_
  rw [step_chain.1,step_chain.2.1,step_chain.2.2.1,step_chain.2.2.2,
    BackwardImageZeroWitness.step_chain.2.2.2]

theorem image_three_steps : orbit image 3=11*10^35*(10^37-1) := by
  change step (step (step image))=_
  rw [step_chain.2.2.1,step_chain.2.2.2,
    BackwardImageZeroWitness.step_chain.2.2.2]

theorem zero_second_image : columnSum imageDigits 71 1=0 := by decide

theorem all_five_antecedents :
    ∀ t, t<5 → ¬Palindrome (orbit before t) ∧ orbit before t%99=0 := by
  have hf : ∀ t : Fin 5,
      ¬Palindrome (orbit before t.val) ∧ orbit before t.val%99=0 := by decide
  intro t ht
  exact hf ⟨t,ht⟩

theorem image_antecedents :
    ∀ t, t<3 → ¬Palindrome (orbit image t) ∧ orbit image t%99=0 := by
  intro t ht
  simpa only [image_is_second_image,orbit_from_step,Nat.add_assoc] using
    all_five_antecedents (t+2) (by omega)

/-- Two genuine preceding additions, with nonpalindromic divisible-by-99
antecedents throughout, do not repair blanket backward positivity. -/
theorem not_second_image_backward_positive :
    ¬(∀ (x n L s m : Nat) (d : Nat → Nat),
      0<x →
      (∀ t, t<2 → ¬Palindrome (orbit x t) ∧ orbit x t%99=0) →
      n=step (step x) → Canonical n d L → 27≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t) ∧ orbit n t%99=0) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hz := h before image 71 35 3 imageDigits (by decide)
    (fun t ht => all_five_antecedents t (by omega))
    image_is_second_image image_canonical (by decide) (by decide)
    image_antecedents image_three_steps 1 (by decide)
  rw [zero_second_image] at hz
  omega

#print axioms before_canonical
#print axioms image_canonical
#print axioms paired_rows
#print axioms step_chain
#print axioms image_is_second_image
#print axioms five_steps
#print axioms image_three_steps
#print axioms zero_second_image
#print axioms all_five_antecedents
#print axioms image_antecedents
#print axioms not_second_image_backward_positive
end X07AdaptiveZeros.BackwardSecondImageZeroWitness

