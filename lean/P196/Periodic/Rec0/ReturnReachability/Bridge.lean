import P196.Periodic.Rec0.ReturnReachability.Residues
import P196.Periodic.Rec0.ReturnReachability.Admissibility

/-! Necessary clock restriction for rec0 returns whose ordinary orbit
intersects the actual 196 orbit. No intersection or return is supplied. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false

theorem seed_not_dvd3_of_orbit_intersection
    (q : Nat) (C : List Nat) (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q C) n = Lychrel196.orbit 196 t) :
    ¬ 3 ∣ seed q C := by
  intro hd
  have horbit := Agent423.TemporalResidues.orbit_preserves_divisor99
    3 (seed q C) n (by decide) hd
  rw [hjoin] at horbit
  exact Agent315.TemporalColumn99.not_dvd3_orbit196 t horbit

theorem reference_period_multiple240_of_intersection
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (hperiod : 8 ∣ T) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q0 C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (reference_period_eq_eighty_gain T q0 e C hC hperiod hq0 hret)
    (raw_return_time_divisible_six T q0 e C hret
      (seed_not_dvd3_of_orbit_intersection q0 C n t hjoin))

theorem shielded_period_multiple240_of_intersection
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hperiod : 8 ∣ T)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q0 C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (shielded_reference_period_eq_eighty_gain qmin T hshield C hC
      q0 e hq0 hperiod hret)
    (raw_return_time_divisible_six T q0 e C hret
      (seed_not_dvd3_of_orbit_intersection q0 C n t hjoin))

#print axioms seed_not_dvd3_of_orbit_intersection
#print axioms reference_period_multiple240_of_intersection
#print axioms shielded_period_multiple240_of_intersection

/-- The period format is derived from the returned exterior. -/
theorem reference_intersection_period240
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q0 C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (reference_clock T q0 e C hC hq0 hret).2
    (raw_return_time_divisible_six T q0 e C hret
      (seed_not_dvd3_of_orbit_intersection q0 C n t hjoin))

/-- No assumed phase-period condition remains. -/
theorem shielded_intersection_period240
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q0 C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (shielded_reference_clock qmin T hshield C hC q0 e hq0 hret).2
    (raw_return_time_divisible_six T q0 e C hret
      (seed_not_dvd3_of_orbit_intersection q0 C n t hjoin))

#print axioms reference_intersection_period240
#print axioms shielded_intersection_period240

/-- Full conservative-reserve return and actual intersection suffice.
The coefficient bound follows at positive time; zero time is handled
by zero gain. Phase divisibility is derived in both cases. -/
theorem raw_reference_intersection_period240
    (T q0 e : Nat) (C : List Nat) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q0 C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (reference_clock_of_raw_return T q0 e C hq0 hret).2
    (raw_return_time_divisible_six T q0 e C hret
      (seed_not_dvd3_of_orbit_intersection q0 C n t hjoin))

/-- Full sharp-shield return and actual intersection suffice. -/
theorem raw_shielded_intersection_period240
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (q0 e : Nat) (hq0 : qmin ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q0 C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (shielded_reference_clock_of_raw_return qmin T hshield C q0 e hq0 hret).2
    (raw_return_time_divisible_six T q0 e C hret
      (seed_not_dvd3_of_orbit_intersection q0 C n t hjoin))

#print axioms raw_reference_intersection_period240
#print axioms raw_shielded_intersection_period240
end P8ReturnReachability
