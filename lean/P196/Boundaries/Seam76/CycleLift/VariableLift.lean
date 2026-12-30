import P196.Boundaries.Seam76.CycleLift.VariableAcceptance
import P196.Boundaries.Seam76.CycleLift.Lift

/-! Acceptance of the first 76 original N76 edges suffices for the complete
456-edge cycle, with no prescribed seam width and no independent carry,
normalization, modular residue, or list-splice premise. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

theorem all456_from_first76_variable (Q : Nat → List Nat)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ t, t < 456 → mwedgeOK 10 (edge Q t) = true := by
  have bounded := first76_seams_bounded Q h
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases hsmall : t < 76
    · exact h t hsmall
    · have hp : t - 76 < t := by omega
      have hs : t - 76 < 380 := by omega
      have hprev := ih (t - 76) hp (by omega)
      have hshift := edge_shift76_variable Q (t - 76) hs
        (bounded ((t - 76) % 76) (Nat.mod_lt _ (by decide)))
      have he : t - 76 + 76 = t := by omega
      simpa only [he] using hshift.mpr hprev

theorem first76_iff_all456_variable (Q : Nat → List Nat) :
    (∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) ↔
      (∀ t, t < 456 → mwedgeOK 10 (edge Q t) = true) := by
  constructor
  · exact all456_from_first76_variable Q
  · intro h t ht
    exact h t (by omega)

theorem cycle_return_from_first76_variable (Q : Nat → List Nat)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    orbit 10 (seed Q a k) 456 = seed Q (a + 3) (k + 18) := by
  exact cycle_return Q (all456_from_first76_variable Q h) a k ha hk

theorem lychrel_from_first76_variable (Q : Nat → List Nat)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed Q a k ∧ Lychrel 10 (seed Q a k) := by
  exact lychrel_from_full_acceptance Q (all456_from_first76_variable Q h) a k ha hk

#print axioms all456_from_first76_variable
#print axioms first76_iff_all456_variable
#print axioms cycle_return_from_first76_variable
#print axioms lychrel_from_first76_variable

end N76CycleLift
