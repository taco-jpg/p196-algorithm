import P196.Boundaries.Seam152.SeedReachability.OrbitSeparation
import P196.Boundaries.Seam152.LapCharge.PhysicalLaps

/-! Original accepted N152 edges force zero seam mass modulo3. Composing
that physical theorem with the exact ordinary seed formula proves that
every orbit supplied by this family is disjoint from the actual196 orbit.
This excludes a proposed reachability route, not decimal Lychrel existence
and not the conjecture concerning196 itself.
-/
namespace N152SeedReachability

open MovingWall N152Audit

set_option Elab.async false

theorem accepted_seed_dvd3 (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (a k : Nat) : 3 ∣ N76CycleLift.seed Q a k :=
  seed_dvd3_of_mass Q a k
    (N152LapCharge.Physical.first152_mass_root Q hE).2

theorem accepted_seed_ne_orbit196 (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (a k t : Nat) :
    N76CycleLift.seed Q a k ≠ Lychrel196.orbit 196 t :=
  seed_ne_orbit196_of_mass Q a k t
    (N152LapCharge.Physical.first152_mass_root Q hE).2

theorem accepted_seed_orbits_disjoint196 (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (a k n t : Nat) :
    Lychrel196.orbit (N76CycleLift.seed Q a k) n ≠
      Lychrel196.orbit 196 t :=
  seed_orbits_disjoint196_of_mass Q a k n t
    (N152LapCharge.Physical.first152_mass_root Q hE).2

#print axioms accepted_seed_dvd3
#print axioms accepted_seed_ne_orbit196
#print axioms accepted_seed_orbits_disjoint196
end N152SeedReachability
