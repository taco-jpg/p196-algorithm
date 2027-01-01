import P196.Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel
import P196.Original196ModElevenHistoryDomain

/-!
SOURCE_ONLY_UNCOMPILED.
An additive boundary for the exact HistoryDomain predicate.
This file names its own precise one-step safety property. It does not
identify that property with any uninspected Safe/Bad observer predicate.
The witness is the already fixed SAME rows6,7,8; there is no new search.
-/
namespace Agent107.FoldedTransducer.ModElevenHistoryDomain

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

set_option autoImplicit false
set_option Elab.async false

def HasPalindromicNextRealization (w : Word) : Prop :=
  ∃ (n L : Nat) (d : Nat → Nat),
    Canonical n d L ∧ foldPrefix L (columnSum d L) = w ∧
      Palindrome (step n)

theorem physical_countermodel_domain_z :
    ModElevenImage (foldPrefix 44 (exampleColumns 7)) := by
  refine ⟨44, exampleColumns 6, example_admissible 6 (by decide),
    ?_, ?_⟩
  · decide
  · decide

theorem physical_countermodel_next_pal_z :
    HasPalindromicNextRealization (foldPrefix 44 (exampleColumns 7)) := by
  refine ⟨exampleValue 7, 44, exampleDigits 7,
    example_canonical 7 (by decide), rfl, ?_⟩
  rw [example_steps 7 (by decide)]
  exact example_first_hit.2

/-- Full prior physical window first, both true widths/centers, and the
complete same row6 -> row7 map remain in the public witness. -/
theorem physical_countermodel_domain_boundary :
    PhysicalWindow exampleValue exampleWidth exampleDigits 111 ∧
    Admissible 44 (exampleColumns 6) ∧
    Admissible 44 (exampleColumns 7) ∧
    SameIncomingDigits (exampleDigits 6) (exampleDigits 7) 44 44 ∧
    ModElevenImage (foldPrefix 44 (exampleColumns 7)) ∧
    HasPalindromicNextRealization (foldPrefix 44 (exampleColumns 7)) := by
  exact ⟨example_physical_window, example_admissible 6 (by decide),
    example_admissible 7 (by decide), example_incoming 6 (by decide),
    physical_countermodel_domain_z, physical_countermodel_next_pal_z⟩

/-- Only this explicitly written universal one-step safety property is
refuted. The original domain membership/closure claims stay unchanged. -/
theorem physical_countermodel_domain_not_next_safe :
    ¬ (∀ w : Word, HistoryDomain w → ¬ HasPalindromicNextRealization w) := by
  intro h
  exact h (foldPrefix 44 (exampleColumns 7))
    (Or.inr physical_countermodel_domain_z) physical_countermodel_next_pal_z

end Agent107.FoldedTransducer.ModElevenHistoryDomain
