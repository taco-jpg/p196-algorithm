import P196.Orbit196.Obstructions.ObservationSeparation.PrefixPalindromeObstruction

/-! The actual105 collision persists after recording the full decimal
digit sum. The existing exact exterior-obstruction source is unchanged. -/
namespace Orbit196N228Separation
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def palindrome105MassWitness : Nat :=
  6848865996895909090909041409090909095986995688486

def exterior11MassObservation (n : Nat) :
    (Nat × List Nat × List Nat × Nat) × Nat :=
  (exterior11Observation n, (digits 10 n).sum)

theorem palindrome105Mass_is_palindrome :
    IsPal 10 palindrome105MassWitness := by
  decide +kernel

theorem actual105_digit_sum :
    (digits 10 (orbit 10 196 105)).sum = 281 := by
  rw [orbit105_value]
  decide +kernel

theorem palindrome105Mass_digit_sum :
    (digits 10 palindrome105MassWitness).sum = 281 := by
  decide +kernel

/-- Same ordered exterior11 blocks, exact width49, residue11 modulo99,
and exact digit sum281. The palindrome is a different ordinary integer. -/
theorem actual105_palindrome_mass_observation_collision :
    exterior11MassObservation (orbit 10 196 105) =
      exterior11MassObservation palindrome105MassWitness := by
  rw [orbit105_value]
  decide +kernel

theorem actual105_ne_palindrome105Mass :
    orbit 10 196 105 ≠ palindrome105MassWitness := by
  rw [orbit105_value]
  decide +kernel

theorem no_exterior11_mass_orbit_valid_palindrome_classifier :
    ¬ ∃ I : ((Nat × List Nat × List Nat × Nat) × Nat) → Prop,
      (∀ t, I (exterior11MassObservation (orbit 10 196 t))) ∧
      (∀ n, I (exterior11MassObservation n) → ¬ IsPal 10 n) := by
  rintro ⟨I, horbit, hexclude⟩
  have h := horbit 105
  rw [actual105_palindrome_mass_observation_collision] at h
  exact hexclude palindrome105MassWitness h palindrome105Mass_is_palindrome

theorem no_exterior11_mass_nonpalindrome_invariant :
    ¬ ∃ I : ((Nat × List Nat × List Nat × Nat) × Nat) → Prop,
      I (exterior11MassObservation 196) ∧
      (∀ n, I (exterior11MassObservation n) →
        I (exterior11MassObservation (step 10 n))) ∧
      (∀ n, I (exterior11MassObservation n) → ¬ IsPal 10 n) := by
  rintro ⟨I, hstart, hclosed, hexclude⟩
  apply no_exterior11_mass_orbit_valid_palindrome_classifier
  refine ⟨I, ?_, hexclude⟩
  intro t
  induction t with
  | zero => exact hstart
  | succ t ih => exact hclosed (orbit 10 196 t) ih

#print axioms palindrome105Mass_is_palindrome
#print axioms actual105_digit_sum
#print axioms actual105_palindrome_mass_observation_collision
#print axioms actual105_ne_palindrome105Mass
#print axioms no_exterior11_mass_orbit_valid_palindrome_classifier
#print axioms no_exterior11_mass_nonpalindrome_invariant
end Orbit196N228Separation

