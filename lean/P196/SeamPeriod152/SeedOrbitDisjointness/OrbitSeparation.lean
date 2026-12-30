import P196.SeamPeriod152.SeedOrbitDisjointness.SeedResidue
import P196.EightPalindromeFamilyExclusions.TemporalResidues

/-! The entire ordinary orbit stays in the imported divisible-by-three
class when the exact initial seam mass has residue zero. No physical
acceptance-to-mass implication is assumed to have been established here.
-/
namespace N152SeedReachability

set_option Elab.async false

theorem seed_dvd3_of_mass (Q : Nat → List Nat) (a k : Nat)
    (hQ : (Q 0).sum % 3 = 0) :
    3 ∣ N76CycleLift.seed Q a k := by
  apply Nat.dvd_of_mod_eq_zero
  rw [seed_mod3]
  omega

theorem seed_orbit_dvd3_of_mass (Q : Nat → List Nat) (a k n : Nat)
    (hQ : (Q 0).sum % 3 = 0) :
    3 ∣ Lychrel196.orbit (N76CycleLift.seed Q a k) n :=
  Agent423.TemporalResidues.orbit_preserves_divisor99 3 _ n
    (by decide) (seed_dvd3_of_mass Q a k hQ)

theorem seed_orbits_disjoint196_of_mass
    (Q : Nat → List Nat) (a k n t : Nat)
    (hQ : (Q 0).sum % 3 = 0) :
    Lychrel196.orbit (N76CycleLift.seed Q a k) n ≠
      Lychrel196.orbit 196 t := by
  have hd := seed_orbit_dvd3_of_mass Q a k n hQ
  intro he
  rw [he] at hd
  exact Agent315.TemporalColumn99.not_dvd3_orbit196 t hd

#print axioms seed_dvd3_of_mass
#print axioms seed_orbit_dvd3_of_mass
#print axioms seed_orbits_disjoint196_of_mass
end N152SeedReachability
