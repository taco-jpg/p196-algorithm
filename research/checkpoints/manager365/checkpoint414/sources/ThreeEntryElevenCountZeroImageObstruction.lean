import P196.Direct196Nongrowth.ProfiledFrontier
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
SOURCE_ONLY_UNCOMPILED.
A bounded diagnostic for G_K3_HEAD11_COUNT0, not an actual196 exclusion.
The rejected numeric entry has no predecessor. A different canonical
representative of its entire folded row does have a genuine predecessor
and has exactly the same next value. No original orbit clock or complete
earlier prefix is supplied by these fixed statements.
The guarded suffix is the exact folded suffix used by the existing
72ad2ee7af2269df4cf000d11451ae42ef5e7515 physical obstruction, placed twice
in one fixed width42 row. There is no parameterized family or enumeration.
-/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroImageObstruction

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def rejectedValue : Nat := 5917300099000000000000000000005917300099
def imageSourceValue : Nat := 7004200197000000000099999999999993199090
def imageValue : Nat := 7914114197000000000000000000007903223097
def nextValue : Nat := 15817337294000000000000000000015817337294
def guardedBValue : Nat := 119281418201000000000000000000119281418201
def guardedCValue : Nat := 222095601112000000000000000000222095601112
def guardedDValue : Nat := 433202191334000000000000000000433202191334

def fixedDigits (n i : Nat) : Nat := (n / 10^i) % 10
def fixedColumns (n L : Nat) : Nat → Nat := columnSum (fixedDigits n) L

private theorem digit_bound (n i : Nat) : fixedDigits n i ≤ 9 := by
  have bound := Nat.mod_lt (n / 10^i) (by decide : 0 < 10)
  change (n / 10^i) % 10 ≤ 9
  omega

private theorem bounded_from_fin {L : Nat} {p : Nat → Prop}
    (held : ∀ i : Fin L, p i.val) : ∀ i, i < L → p i := by
  intro i room
  exact held ⟨i, room⟩

private theorem admissible_from_fin (L : Nat) (q : Nat → Nat)
    (held : 0 < L ∧ 0 < q 0 ∧
      ∀ i : Fin L, q i.val ≤ 18 ∧ q i.val = q (L-1-i.val) ∧
        (i.val = L-1-i.val → q i.val % 2 = 0)) :
    Admissible L q := by
  refine ⟨held.1, held.2.1, ?_, ?_, ?_⟩
  · intro i room
    exact (held.2.2 ⟨i, room⟩).1
  · intro i room
    exact (held.2.2 ⟨i, room⟩).2.1
  · intro i room center
    exact (held.2.2 ⟨i, room⟩).2.2 center

theorem rejected_canonical :
    Canonical rejectedValue (fixedDigits rejectedValue) 40 := by
  exact ⟨by decide, fun i _ => digit_bound _ i, by decide, by decide⟩

theorem image_source_canonical :
    Canonical imageSourceValue (fixedDigits imageSourceValue) 40 := by
  exact ⟨by decide, fun i _ => digit_bound _ i, by decide, by decide⟩

theorem image_canonical :
    Canonical imageValue (fixedDigits imageValue) 40 := by
  exact ⟨by decide, fun i _ => digit_bound _ i, by decide, by decide⟩

theorem next_canonical :
    Canonical nextValue (fixedDigits nextValue) 41 := by
  exact ⟨by decide, fun i _ => digit_bound _ i, by decide, by decide⟩

/-- Both width modes are retained until the original digit equations
exclude them for this exact numeric target. -/
theorem rejected_not_canonical_image
    (n K : Nat) (d : Nat → Nat) (canonical : Canonical n d K) :
    step n ≠ rejectedValue := by
  intro stepEqual
  have incoming := canonical_step_digits n rejectedValue K 40
    d (fixedDigits rejectedValue) canonical rejected_canonical stepEqual
  rcases incoming.digits with ⟨flat, width, digits⟩ | ⟨growing, width, digits⟩
  · have same : K = 40 := by omega
    subst K
    have units := digits 0 (by decide)
    have leading := digits 39 (by decide)
    have bound := columnSum_bounded d 40 canonical.2.1 0 (by decide)
    have bit := incoming.carry_bounds 39 (by decide)
    have symmetry : columnSum d 40 39 = columnSum d 40 0 := by
      simpa only [show 40 - 1 - 39 = 0 by decide] using
        columnSum_symmetric d 40 39 (by decide)
    change (columnSum d 40 0 + carry (columnSum d 40) 0) % 10 = 9 at units
    change (columnSum d 40 39 + carry (columnSum d 40) 39) % 10 = 5 at leading
    rw [symmetry] at leading
    have zero : carry (columnSum d 40) 0 = 0 := rfl
    rw [zero] at units
    omega
  · have same : K = 39 := by omega
    subst K
    have leading := digits 39 (by decide)
    have outputOne : extended (columnSum d 39) 39 39 = 1 := by
      simp only [extended, Nat.lt_irrefl, if_false, growing]
    have targetFive : fixedDigits rejectedValue 39 = 5 := by decide
    rw [outputOne, targetFive] at leading
    omega

theorem rejected_not_step (n : Nat) : step n ≠ rejectedValue := by
  by_cases zero : n = 0
  · subst n
    decide
  · obtain ⟨d, K, canonical⟩ := canonical_exists n (Nat.pos_of_ne_zero zero)
    exact rejected_not_canonical_image n K d canonical

/-- This is a genuine entire-row image witness, with fixed digit
representatives, actual width transport and both original digit modes.
It does not replace any digit witness in the actual196 caller. -/
theorem compatible_representative_image :
    Canonical imageSourceValue (fixedDigits imageSourceValue) 40 ∧
    Canonical imageValue (fixedDigits imageValue) 40 ∧
    Canonical nextValue (fixedDigits nextValue) 41 ∧
    step imageSourceValue = imageValue ∧
    step imageValue = nextValue ∧
    step rejectedValue = nextValue ∧
    SameIncomingDigits (fixedDigits imageSourceValue) (fixedDigits imageValue) 40 40 ∧
    SameIncomingDigits (fixedDigits imageValue) (fixedDigits nextValue) 40 41 ∧
    (∀ i, i < 40 →
      fixedColumns imageValue 40 i = fixedColumns rejectedValue 40 i) ∧
    carry (fixedColumns imageSourceValue 40) 40 = 0 ∧
    fixedColumns imageSourceValue 40 0 = 7 ∧
    carry (fixedColumns imageSourceValue 40) 39 = 0 ∧
    carry (fixedColumns imageValue 40) 40 = 1 ∧
    fixedColumns imageValue 40 0 = 14 ∧
    fixedColumns imageValue 40 1 = 18 := by
  have firstStep : step imageSourceValue = imageValue := by decide
  have nextStep : step imageValue = nextValue := by decide
  have firstMap := canonical_step_digits imageSourceValue imageValue 40 40
    (fixedDigits imageSourceValue) (fixedDigits imageValue)
    image_source_canonical image_canonical firstStep
  have nextMap := canonical_step_digits imageValue nextValue 40 41
    (fixedDigits imageValue) (fixedDigits nextValue)
    image_canonical next_canonical nextStep
  refine ⟨image_source_canonical, image_canonical, next_canonical,
    firstStep, nextStep, by decide, firstMap, nextMap,
    bounded_from_fin (by decide), by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Full actual carry sums are checked at every physical coefficient.
In particular the four coefficient9 positions use inlet sums1/1. -/
theorem fixed_guarded_suffix :
    Admissible 42 (fixedColumns guardedBValue 42) ∧
    Admissible 42 (fixedColumns guardedCValue 42) ∧
    Admissible 42 (fixedColumns guardedDValue 42) ∧
    carry (fixedColumns guardedBValue 42) 42 = 0 ∧
    carry (fixedColumns guardedCValue 42) 42 = 0 ∧
    carry (fixedColumns guardedDValue 42) 42 = 0 ∧
    (∀ i, i < 42 →
      nextColumns (fixedColumns guardedBValue 42) 42 i =
        fixedColumns guardedCValue 42 i) ∧
    (∀ i, i < 42 →
      nextColumns (fixedColumns guardedCValue 42) 42 i =
        fixedColumns guardedDValue 42 i) ∧
    (∃ i, i < 42 ∧ 10 ≤ fixedColumns guardedBValue 42 i) ∧
    (∃ i, i < 42 ∧ 10 ≤ fixedColumns guardedCValue 42 i) ∧
    (∀ i, i < 42 → fixedColumns guardedDValue 42 i ≤ 9) ∧
    (∀ i, i < 42 →
      DoubleLowGuard (fixedColumns guardedBValue 42 i)
        (carry (fixedColumns guardedBValue 42) i +
          carry (fixedColumns guardedBValue 42) (42-1-i))
        (carry (nextColumns (fixedColumns guardedBValue 42) 42) i +
          carry (nextColumns (fixedColumns guardedBValue 42) 42) (42-1-i))) ∧
    fixedColumns guardedBValue 42 0 = 2 ∧
    fixedColumns guardedCValue 42 0 = 4 ∧
    fixedColumns guardedDValue 42 0 = 8 := by
  refine ⟨admissible_from_fin _ _ (by decide),
    admissible_from_fin _ _ (by decide), admissible_from_fin _ _ (by decide),
    by decide, by decide, by decide,
    bounded_from_fin (by decide), bounded_from_fin (by decide),
    ⟨2, by decide, by decide⟩, ⟨5, by decide, by decide⟩,
    bounded_from_fin (by decide), bounded_from_fin (by decide),
    by decide, by decide, by decide⟩

/-- Numeric nonimage of one representative is insufficient to exclude
its entire folded row, even after demanding a canonical predecessor. -/
theorem numeric_rejection_does_not_exclude_folded_image :
    (∀ n : Nat, step n ≠ rejectedValue) ∧
    ∃ n N : Nat, ∃ d : Nat → Nat,
      Canonical N d 40 ∧ step n = N ∧
      (∀ i, i < 40 → columnSum d 40 i = fixedColumns rejectedValue 40 i) ∧
      step N = nextValue := by
  refine ⟨rejected_not_step, imageSourceValue, imageValue,
    fixedDigits imageValue, image_canonical, by decide, ?_, by decide⟩
  exact bounded_from_fin (by decide)

end Direct196Nongrowth.ThreeEntryElevenCountZeroImageObstruction
