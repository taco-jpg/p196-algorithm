import P196.Boundaries.Seam76.CycleLift.Acceptance
import P196.Boundaries.Seam76.CycleLift.Assembly

/-! The first 76 original N76 edges suffice for the complete 456-edge moving
wall cycle. This module supplies no seam witness; its hypotheses remain the
actual original checker acceptance and the stated 18-coefficient widths. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

theorem first76_seams_bounded (Q : Nat → List Nat)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ t, t < 76 → ∀ v ∈ Q t, v ≤ 18 := by
  intro t ht v hv
  have hb := (mwedgeOK_sound (h t ht)).1.boundJ
  apply hb v
  change v ∈ junction (pieces t) (Q (t % 76))
  rw [Nat.mod_eq_of_lt ht]
  simp only [junction, List.mem_append]
  exact Or.inl (Or.inr hv)

/-- Exact full-cycle acceptance follows by the proved raw-list phase lift,
not merely by a repeated modular residue or a numeric value equality. -/
theorem all456_from_first76 (Q : Nat → List Nat)
    (width : ∀ t, t < 76 → (Q t).length = 18)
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
      have hshift := edge_shift76 Q (t - 76) hs
        (width ((t - 76) % 76) (Nat.mod_lt _ (by decide)))
        (width ((t - 76 + 1) % 76) (Nat.mod_lt _ (by decide)))
        (bounded ((t - 76) % 76) (Nat.mod_lt _ (by decide)))
      have he : t - 76 + 76 = t := by omega
      simpa only [he] using hshift.mpr hprev

theorem first76_iff_all456 (Q : Nat → List Nat)
    (width : ∀ t, t < 76 → (Q t).length = 18) :
    (∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) ↔
      (∀ t, t < 456 → mwedgeOK 10 (edge Q t) = true) := by
  constructor
  · exact all456_from_first76 Q width
  · intro h t ht
    exact h t (by omega)

/-- Ordinary decimal palindrome freedom at every time follows from a
76-edge witness, with the full moving-wall cycle and its nonnegative gains
established by the imported assembly ledger. No such witness is asserted. -/
theorem lychrel_from_first76 (Q : Nat → List Nat)
    (width : ∀ t, t < 76 → (Q t).length = 18)
    (h : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed Q a k ∧ Lychrel 10 (seed Q a k) := by
  exact lychrel_from_full_acceptance Q (all456_from_first76 Q width h) a k ha hk

#print axioms first76_seams_bounded
#print axioms all456_from_first76
#print axioms first76_iff_all456
#print axioms lychrel_from_first76

end N76CycleLift
