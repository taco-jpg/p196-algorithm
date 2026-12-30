import P196.Boundaries.Seam228.CycleLift.Assembly
import P196.Boundaries.Seam228.CycleLift.PhysicalMass
import P196.Boundaries.Seam152.SeedReachability.SeedResidue

/-! A concrete modularly compatible branch of the228-phase target. The
ordinary seed formula is imported from the separately verified parent.
Matching a residue of196 is not a reachability or seam-existence proof. -/
namespace N228Construction

open Agent120.Neutral N76CycleLift

set_option Elab.async false

theorem mass2_seed_mod9 (Q : Nat → List Nat)
    (hQ : (Q 0).sum % 9 = 2) (a : Nat) :
    seed Q a 4 % 9 = 196 % 9 := by
  have h := N152SeedReachability.seed_mod9 Q a 4
  omega

/-- Exact remaining constructive obligation: an actual first228 seam with
root mass2 mod9 supplies an ordinary positive Lychrel seed in196's mod9
class. Its three root masses have residues2,5,8; no such seam is asserted. -/
theorem mass2_ordinary_interface (Q : Nat → List Nat) (hE : First228 Q)
    (hQ : (Q 0).sum % 9 = 2) (a : Nat) (ha : 2 ≤ a) :
    0 < seed Q a 4 ∧ Lychrel 10 (seed Q a 4) ∧
    seed Q a 4 % 9 = 196 % 9 ∧
    (Q 76).sum % 9 = 5 ∧ (Q 152).sum % 9 = 8 := by
  have hl := lychrel_from_first228 Q hE a 4 ha (by decide)
  have hm := first228_mass2_roots Q hE hQ
  exact ⟨hl.1, hl.2, mass2_seed_mod9 Q hQ a, hm.1, hm.2⟩

#print axioms mass2_seed_mod9
#print axioms mass2_ordinary_interface
end N228Construction
