import P196.Boundaries.Seam228.CycleLift.Target
import P196.Boundaries.Seam228.CycleLift.ClosedAssembly

/-! Exact specialization of the shared ordinary fixture certificate to a
228-phase seam. The two complete seam periods fit the original456 edges. -/
namespace N228Construction

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

def cycle228 (Q : Nat → List Nat) : List MWEdge :=
  N76Fixture.fullChain (fun t => Q (t % 228))

theorem cycle228_checked (Q : Nat → List Nat) (hE : First228 Q) :
    mwcycleOK 10 (cycle228 Q) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (Q 0)) (pieces 0).V (pieces 0).C = true :=
  N76Fixture.closed_cycle_checked (fun t => Q (t % 228)) (by rfl)
    (all456_from_first228 Q hE)

theorem cycle228_ordinary_return (Q : Nat → List Nat) (hE : First228 Q)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    orbit 10 (seed Q a k) 456 = seed Q (a + 3) (k + 18) := by
  simpa only [seed, Nat.zero_mod] using
    N76Fixture.closed_ordinary_return (fun t => Q (t % 228)) (by rfl)
      (all456_from_first228 Q hE) a k ha hk

/-- A genuine228-edge seam witness would give ordinary all-time palindrome
freedom. This theorem supplies the interface, not such a witness. -/
theorem lychrel_from_first228 (Q : Nat → List Nat) (hE : First228 Q)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed Q a k ∧ Lychrel 10 (seed Q a k) := by
  simpa only [seed, Nat.zero_mod] using
    N76Fixture.closed_lychrel (fun t => Q (t % 228)) (by rfl)
      (all456_from_first228 Q hE) a k ha hk

#print axioms cycle228_checked
#print axioms cycle228_ordinary_return
#print axioms lychrel_from_first228
end N228Construction
