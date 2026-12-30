import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.

An additional complete incoming edge to the existing relaxed ninth-one
witness. Its old successor edge is reused by reference, not reproved.
No actual196 membership, complete high-history branch, or first-hit
hypothesis is asserted. This new incoming step is nongrowing.
-/
namespace P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def incomingWord : List Nat :=
  [2,11,7,12,10,11,17,15,9,9,15,17,11,10,12,7,11,2]

def incoming (i : Nat) : Nat := incomingWord[i]!

def incomingDigitsWord : List Nat :=
  [1,9,7,9,9,9,9,9,9,0,6,8,2,1,3,0,2,1]

def incomingDigits (i : Nat) : Nat := incomingDigitsWord[i]!

/-- An explicit complete admissible word and its complete image.
All finite conditions are checked over Fin18 and then transported to
the Nat-indexed Foundation definitions. -/
theorem admissible18_incoming_to_ninth_one_predecessor :
    Admissible 18 incoming ∧
    carry incoming 18 = 0 ∧
    nextWidth incoming 18 = 18 ∧
    (List.range 18).map (nextColumns incoming 18) =
      [5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5] := by
  have hBound : ∀ i : Fin 18, incoming i.val ≤ 18 := by decide
  have hSymm : ∀ i : Fin 18,
      incoming i.val = incoming (18 - 1 - i.val) := by decide
  have hCentre : ∀ i : Fin 18,
      i.val = 18 - 1 - i.val → incoming i.val % 2 = 0 := by decide
  have hAdmissible : Admissible 18 incoming := by
    refine ⟨by decide, by decide, ?_, ?_, ?_⟩
    · intro i hi
      exact hBound ⟨i, hi⟩
    · intro i hi
      exact hSymm ⟨i, hi⟩
    · intro i hi hFixed
      exact hCentre ⟨i, hi⟩ hFixed
  exact ⟨hAdmissible, by decide, by decide, by decide⟩

/-- The same finite word is represented by a positive decimal input.
Its explicit reverse-add successor has the canonical output digits used
by the first theorem. This does not assert an actual196 orbit occurrence. -/
theorem numeric_incoming_to_ninth_one_predecessor :
    0 < (120312860999999791 : Nat) ∧
    Canonical 120312860999999791 incomingDigits 18 ∧
    (∀ i, i < 18 → columnSum incomingDigits 18 i = incoming i) ∧
    Lychrel196.step 120312860999999791 = 318312860068212812 ∧
    Canonical (Lychrel196.step 120312860999999791)
      (output incoming) 18 := by
  have hDigits : ∀ i : Fin 18, incomingDigits i.val ≤ 9 := by decide
  have hColumns : ∀ i : Fin 18,
      columnSum incomingDigits 18 i.val = incoming i.val := by decide
  have hOutput : ∀ i : Fin 18, output incoming i.val ≤ 9 := by decide
  have hInputCanonical : Canonical 120312860999999791 incomingDigits 18 := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    exact hDigits ⟨i, hi⟩
  have hStep : Lychrel196.step 120312860999999791 = 318312860068212812 := by
    decide
  refine ⟨by decide, hInputCanonical, ?_, hStep, ?_⟩
  · intro i hi
    exact hColumns ⟨i, hi⟩
  · rw [hStep]
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    exact hOutput ⟨i, hi⟩

#print axioms admissible18_incoming_to_ninth_one_predecessor
#print axioms numeric_incoming_to_ninth_one_predecessor

end P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness
