import P196.Orbit196.Obstructions.ObservationSeparation.PrefixPalindromeMassObstruction
import P196.Orbit196.Obstructions.ObservationSeparation.Orbit602Checkpoints.Part602

/-! The joint exterior observation also fails to distinguish an actual196
state from a palindrome predecessor. This rules out a next-step safety
classifier, not only a classifier of current nonpalindromicity. -/
namespace Orbit196N228Separation
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def palindromePredecessor602 : Nat :=
  160402406219999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999890800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071160430405

theorem orbit602_value :
    orbit 10 196 602 =
      160402406217905044208904741104899811531066417591520789951599273253834842401360726733732654422430214889911487800593473829983177811788722877127992947438410887322997742293412544733732672606419424844725248299406009692510571367102521800841004849990145050971160430405 := by
  exact Orbit602Checkpoints.checkpoint602_value

theorem predecessor602_paired_coefficients_le_nine :
    ∀ q ∈ pairs (digits 10 palindromePredecessor602), q ≤ 9 := by
  decide +kernel

theorem actual602_next_not_palindrome :
    ¬ IsPal 10 (step 10 (orbit 10 196 602)) := by
  rw [orbit602_value]
  decide +kernel

/-- Every paired coefficient of the witness is at most nine, so its
ordinary decimal reverse-add successor is exactly palindromic. -/
theorem predecessor602_next_is_palindrome :
    IsPal 10 (step 10 palindromePredecessor602) := by
  decide +kernel

theorem predecessor602_not_current_palindrome :
    ¬ IsPal 10 palindromePredecessor602 := by
  decide +kernel

theorem actual602_palindrome_predecessor_observation_collision :
    exterior11MassObservation (orbit 10 196 602) =
      exterior11MassObservation palindromePredecessor602 := by
  rw [orbit602_value]
  decide +kernel

theorem actual602_ne_palindromePredecessor602 :
    orbit 10 196 602 ≠ palindromePredecessor602 := by
  rw [orbit602_value]
  decide +kernel

theorem actual602_digit_sum :
    (digits 10 (orbit 10 196 602)).sum = 1117 := by
  rw [orbit602_value]
  decide +kernel

/-- No classifier of ordered exterior11 digits, exact width, mod99,
and full digit sum can contain every actual196 observation while
soundly excluding every one-step palindrome predecessor. -/
theorem no_exterior11_mass_orbit_valid_next_palindrome_classifier :
    ¬ ∃ I : ((Nat × List Nat × List Nat × Nat) × Nat) → Prop,
      (∀ t, I (exterior11MassObservation (orbit 10 196 t))) ∧
      (∀ n, I (exterior11MassObservation n) → ¬ IsPal 10 (step 10 n)) := by
  rintro ⟨I, horbit, hexclude⟩
  have h := horbit 602
  rw [actual602_palindrome_predecessor_observation_collision] at h
  exact hexclude palindromePredecessor602 h predecessor602_next_is_palindrome

/-- The corresponding globally decimal-step-closed next-safety invariant
is impossible with this joint observation. -/
theorem no_exterior11_mass_next_nonpalindrome_invariant :
    ¬ ∃ I : ((Nat × List Nat × List Nat × Nat) × Nat) → Prop,
      I (exterior11MassObservation 196) ∧
      (∀ n, I (exterior11MassObservation n) →
        I (exterior11MassObservation (step 10 n))) ∧
      (∀ n, I (exterior11MassObservation n) → ¬ IsPal 10 (step 10 n)) := by
  rintro ⟨I, hstart, hclosed, hexclude⟩
  apply no_exterior11_mass_orbit_valid_next_palindrome_classifier
  refine ⟨I, ?_, hexclude⟩
  intro t
  induction t with
  | zero => exact hstart
  | succ t ih => exact hclosed (orbit 10 196 t) ih

#print axioms orbit602_value
#print axioms predecessor602_paired_coefficients_le_nine
#print axioms actual602_next_not_palindrome
#print axioms predecessor602_next_is_palindrome
#print axioms predecessor602_not_current_palindrome
#print axioms actual602_palindrome_predecessor_observation_collision
#print axioms actual602_ne_palindromePredecessor602
#print axioms actual602_digit_sum
#print axioms no_exterior11_mass_orbit_valid_next_palindrome_classifier
#print axioms no_exterior11_mass_next_nonpalindrome_invariant
end Orbit196N228Separation

