import P196.Orbit196.Obstructions.ObservationSeparation.PrefixPredecessorObstruction

/-! Time-indexed forms of the exact observation obstructions.
Soundness is required for every decimal integer at each time. No restriction
on reachable integers or consistent histories is silently substituted. -/
namespace Orbit196N228Separation
open Agent120.Neutral
set_option Elab.async false

theorem no_time_exterior11_mass_palindrome_classifier :
    ¬ ∃ J : Nat → ((Nat × List Nat × List Nat × Nat) × Nat) → Prop,
      (∀ t, J t (exterior11MassObservation (orbit 10 196 t))) ∧
      (∀ t n, J t (exterior11MassObservation n) → ¬ IsPal 10 n) := by
  rintro ⟨J, horbit, hsafe⟩
  apply no_exterior11_mass_orbit_valid_palindrome_classifier
  refine ⟨(fun x => ∃ t, J t x), ?_, ?_⟩
  · intro t
    exact ⟨t, horbit t⟩
  · rintro n ⟨t, ht⟩
    exact hsafe t n ht

theorem no_time_exterior11_mass_next_palindrome_classifier :
    ¬ ∃ J : Nat → ((Nat × List Nat × List Nat × Nat) × Nat) → Prop,
      (∀ t, J t (exterior11MassObservation (orbit 10 196 t))) ∧
      (∀ t n, J t (exterior11MassObservation n) →
        ¬ IsPal 10 (step 10 n)) := by
  rintro ⟨J, horbit, hsafe⟩
  apply no_exterior11_mass_orbit_valid_next_palindrome_classifier
  refine ⟨(fun x => ∃ t, J t x), ?_, ?_⟩
  · intro t
    exact ⟨t, horbit t⟩
  · rintro n ⟨t, ht⟩
    exact hsafe t n ht

#print axioms no_time_exterior11_mass_palindrome_classifier
#print axioms no_time_exterior11_mass_next_palindrome_classifier
end Orbit196N228Separation
