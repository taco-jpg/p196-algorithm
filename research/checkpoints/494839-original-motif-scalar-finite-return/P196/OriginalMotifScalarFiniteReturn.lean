import P196.OriginalMotifScalarBoundaryLift

/-!
Finite returned cap calendars extend to all natural clocks using only
their stated endpoint equalities. The modulo-clock proof reuses the
existing scalar_legal_cycle_lychrel argument; the endpoint conversion is
explicit here. The original decimal orbit is supplied by the existing
scalar_legal_path_orbit, for every initial middle length.

The periodic growth clock agrees with the supplied finite clock through
the entire returned segment. No safety, palindrome avoidance, actual196
ancestry, or existence of any legal calendar is asserted.
SOURCE_ONLY_UNCOMPILED. The repaired Lift supplier is native pending.
-/
namespace P196.OriginalMotifScalarFiniteReturn
open P196.OriginalMotifScalarBoundaryLift

set_option autoImplicit false
set_option Elab.async false

/-- Close the actual endpoint seam before repeating a finite calendar. -/
theorem scalar_legal_finite_return_periodic
    (S p : Nat) (x y d g : Nat → Nat) (hp : 0 < p)
    (h : ∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x p = x 0) (hy : y p = y 0) (hd : d p = d 0) :
    ∀ t, LegalScalarBoundary S (x (t%p)) (y (t%p)) (d (t%p))
      (x ((t+1)%p)) (y ((t+1)%p)) (d ((t+1)%p)) (g (t%p)) := by
  have hmod : ∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x ((j+1)%p)) (y ((j+1)%p)) (d ((j+1)%p)) (g j) := by
    intro j hj
    by_cases hn : j+1 < p
    · simpa only [Nat.mod_eq_of_lt hn] using h j hj
    · have he : j+1 = p := by omega
      simpa only [he, Nat.mod_self, hx, hy, hd] using h j hj
  intro t
  have ht := hmod (t%p) (Nat.mod_lt t hp)
  rw [Nat.mod_add_mod] at ht
  exact ht

/-- Periodic extension preserves every growth prefix of the supplied segment. -/
theorem grownMiddle_periodic_prefix
    (g : Nat → Nat) (L p : Nat) :
    ∀ t, t ≤ p →
      grownMiddle (fun j => g (j%p)) L t = grownMiddle g L t := by
  intro t
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro ht
      have htp : t < p := by omega
      simp only [grownMiddle, ih (by omega), Nat.mod_eq_of_lt htp]

/-- The finite return replays the SAME original decimal reverse-and-add
orbit, for every supplied initial middle length and every time. -/
theorem scalar_legal_finite_return_orbit
    (S L p t : Nat) (x y d g : Nat → Nat)
    (hS : 0 < S) (hp : 0 < p)
    (h : ∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x p = x 0) (hy : y p = y 0) (hd : d p = d 0) :
    Lychrel196.orbit (scalarPacked S L (x 0) (y 0) (d 0)) t =
      scalarPacked S (grownMiddle (fun j => g (j%p)) L t)
        (x (t%p)) (y (t%p)) (d (t%p)) := by
  have he := scalar_legal_finite_return_periodic S p x y d g hp h hx hy hd
  have ho := scalar_legal_path_orbit S L
    (fun j => x (j%p)) (fun j => y (j%p))
    (fun j => d (j%p)) (fun j => g (j%p)) hS he t
  simpa only [Nat.zero_mod] using ho

#print axioms P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
#print axioms P196.OriginalMotifScalarFiniteReturn.grownMiddle_periodic_prefix
#print axioms P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_orbit
end P196.OriginalMotifScalarFiniteReturn
