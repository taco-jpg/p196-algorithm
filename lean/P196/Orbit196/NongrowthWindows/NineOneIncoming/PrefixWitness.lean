import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.

A finite counterexample to extending the generic forbidden ninth-zero
prefix to ninth-one. This is a positive decimal input with an actual
reverse-add successor, but no membership in the orbit of 196 is claimed.
No first-hit hypotheses, complete actual24 history, or global frontier
exclusion are supplied.

The predecessor-to-X step is nongrowing. The following step out of X
grows. These are two different carry observations.
-/
namespace P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def predecessorWord : List Nat :=
  [5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5]

def predecessor (i : Nat) : Nat := predecessorWord[i]!

def inputDigitsWord : List Nat :=
  [2,1,8,2,1,2,8,6,0,0,6,8,2,1,3,8,1,3]

def inputDigits (i : Nat) : Nat := inputDigitsWord[i]!

/-- An explicit complete admissible word and its complete image.
All finite conditions are checked over Fin18 and then transported to
the Nat-indexed Foundation definitions. -/
theorem admissible18_ninth_one_image :
    Admissible 18 predecessor ∧
    carry predecessor 18 = 0 ∧
    nextWidth predecessor 18 = 18 ∧
    (List.range 18).map (nextColumns predecessor 18) =
      [10,5,12,11,4,9,13,5,1,1,5,13,9,4,11,12,5,10] ∧
    carry (nextColumns predecessor 18) 18 = 1 := by
  have hBound : ∀ i : Fin 18, predecessor i.val ≤ 18 := by decide
  have hSymm : ∀ i : Fin 18,
      predecessor i.val = predecessor (18 - 1 - i.val) := by decide
  have hCentre : ∀ i : Fin 18,
      i.val = 18 - 1 - i.val → predecessor i.val % 2 = 0 := by decide
  have hAdmissible : Admissible 18 predecessor := by
    refine ⟨by decide, by decide, ?_, ?_, ?_⟩
    · intro i hi
      exact hBound ⟨i, hi⟩
    · intro i hi
      exact hSymm ⟨i, hi⟩
    · intro i hi hFixed
      exact hCentre ⟨i, hi⟩ hFixed
  exact ⟨hAdmissible, by decide, by decide, by decide, by decide⟩

/-- The same finite word is represented by a positive decimal input.
Its explicit reverse-add successor has the canonical output digits used
by the first theorem. This does not assert an actual196 orbit occurrence. -/
theorem numeric_ninth_one_image :
    0 < (318312860068212812 : Nat) ∧
    Canonical 318312860068212812 inputDigits 18 ∧
    (∀ i, i < 18 → columnSum inputDigits 18 i = predecessor i) ∧
    Lychrel196.step 318312860068212812 = 536525720136426625 ∧
    Canonical (Lychrel196.step 318312860068212812)
      (output predecessor) 18 := by
  have hDigits : ∀ i : Fin 18, inputDigits i.val ≤ 9 := by decide
  have hColumns : ∀ i : Fin 18,
      columnSum inputDigits 18 i.val = predecessor i.val := by decide
  have hOutput : ∀ i : Fin 18, output predecessor i.val ≤ 9 := by decide
  have hInputCanonical : Canonical 318312860068212812 inputDigits 18 := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    exact hDigits ⟨i, hi⟩
  have hStep : Lychrel196.step 318312860068212812 = 536525720136426625 := by
    decide
  refine ⟨by decide, hInputCanonical, ?_, hStep, ?_⟩
  · intro i hi
    exact hColumns ⟨i, hi⟩
  · rw [hStep]
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    exact hOutput ⟨i, hi⟩

#print axioms admissible18_ninth_one_image
#print axioms numeric_ninth_one_image

end P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness
