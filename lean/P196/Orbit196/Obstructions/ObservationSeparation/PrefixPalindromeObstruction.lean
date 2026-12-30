import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! An exact obstruction to proving P196 with a finite exterior observation.
The actual105th iterate and an explicit palindrome agree in all eleven
digits at each end, exact decimal width, and residue modulo99. Therefore
no palindrome-avoidance classifier depending only on that observation can
be valid on every actual196 iterate. The existing ordinary decimal orbit,
reversal, and palindrome definitions are imported unchanged. -/
namespace Orbit196N228Separation
open Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def palindrome105Witness : Nat :=
  6848865996800000000000042400000000000086995688486

/-- Exact width, eleven least-significant digits, eleven most-significant
digits, and the complete residue modulo99. Both digit lists retain order. -/
def exterior11Observation (n : Nat) : Nat × List Nat × List Nat × Nat :=
  ((digits 10 n).length, (digits 10 n).take 11,
    (digits 10 n).reverse.take 11, n % 99)

theorem orbit105_value :
    orbit 10 196 105 =
      6848865996871408334989817180984428140686995688486 := by
  decide +kernel

theorem palindrome105_is_palindrome :
    IsPal 10 palindrome105Witness := by
  decide +kernel

theorem actual105_exterior_observation :
    exterior11Observation (orbit 10 196 105) =
      (49, [6,8,4,8,8,6,5,9,9,6,8], [6,8,4,8,8,6,5,9,9,6,8], 11) := by
  rw [orbit105_value]
  decide +kernel

theorem palindrome105_exterior_observation :
    exterior11Observation palindrome105Witness =
      (49, [6,8,4,8,8,6,5,9,9,6,8], [6,8,4,8,8,6,5,9,9,6,8], 11) := by
  decide +kernel

/-- An actual196 orbit state and a genuine palindrome have identical
observations even with separate ordered exterior digits, width, and mod99. -/
theorem actual105_palindrome_observation_collision :
    exterior11Observation (orbit 10 196 105) =
      exterior11Observation palindrome105Witness := by
  rw [actual105_exterior_observation, palindrome105_exterior_observation]

/-- The collision is observational only: the two ordinary integers differ. -/
theorem actual105_ne_palindrome105 :
    orbit 10 196 105 ≠ palindrome105Witness := by
  rw [orbit105_value]
  decide +kernel

theorem actual105_mirror_prefix11 :
    (pairs (digits 10 (orbit 10 196 105))).take 11 =
      [12,16,8,16,16,12,10,18,18,12,16] := by
  rw [orbit105_value]
  decide +kernel

theorem palindrome105_mirror_prefix11 :
    (pairs (digits 10 palindrome105Witness)).take 11 =
      [12,16,8,16,16,12,10,18,18,12,16] := by
  decide +kernel

/-- No classifier of this observation can accept every actual196 state
and soundly reject every decimal palindrome. This conclusion requires no
abstraction-transition or free-carry closure assumption. -/
theorem no_exterior11_orbit_valid_palindrome_classifier :
    ¬ ∃ I : (Nat × List Nat × List Nat × Nat) → Prop,
      (∀ t, I (exterior11Observation (orbit 10 196 t))) ∧
      (∀ n, I (exterior11Observation n) → ¬ IsPal 10 n) := by
  rintro ⟨I, horbit, hexclude⟩
  have h := horbit 105
  rw [actual105_palindrome_observation_collision] at h
  exact hexclude palindrome105Witness h palindrome105_is_palindrome

/-- In particular, a globally decimal-step-closed invariant using only
these observed data cannot prove the196 nonpalindrome conjecture. -/
theorem no_exterior11_nonpalindrome_invariant :
    ¬ ∃ I : (Nat × List Nat × List Nat × Nat) → Prop,
      I (exterior11Observation 196) ∧
      (∀ n, I (exterior11Observation n) →
        I (exterior11Observation (step 10 n))) ∧
      (∀ n, I (exterior11Observation n) → ¬ IsPal 10 n) := by
  rintro ⟨I, hstart, hclosed, hexclude⟩
  apply no_exterior11_orbit_valid_palindrome_classifier
  refine ⟨I, ?_, hexclude⟩
  intro t
  induction t with
  | zero => exact hstart
  | succ t ih => exact hclosed (orbit 10 196 t) ih

#print axioms orbit105_value
#print axioms palindrome105_is_palindrome
#print axioms actual105_palindrome_observation_collision
#print axioms actual105_ne_palindrome105
#print axioms actual105_mirror_prefix11
#print axioms no_exterior11_orbit_valid_palindrome_classifier
#print axioms no_exterior11_nonpalindrome_invariant
end Orbit196N228Separation

