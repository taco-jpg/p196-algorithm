import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness

/-! A one-way finite-OR consequence of the original native Rc predecessor.
The full predecessor conjunction is retained. No converse, disconnected-cycle
elimination, or complete numeric-CNF equivalence is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RouteProjection
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Only already existing Y cells, over the accepted finite target/input list.
The previous input coordinate ranges over the existing DFA states. -/
def ExistingRoute {N : Nat}
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat) (p' : Fin N) : Prop :=
  ∃ letter, (target, letter) ∈ IncomingProfile.Quotient.Table.targetInputPairs ∧
    ∃ a : Fin N, y target letter a p'

def ProjectedRows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop) : Prop :=
  ∀ target p p', rc target p p' →
    Seed M target p p' ∨ ExistingRoute y target p'

/-- Drop only the final transition equality. This implication is one-way. -/
theorem route_predecessor_implies_projection {N : Nat} (M : DFA N)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat) (p p' : Fin N)
    (h : RoutePredecessor M y target p p') :
    ExistingRoute y target p' := by
  rcases h with ⟨letter, hpair, a, hy, _hstep⟩
  exact ⟨letter, hpair, a, hy⟩

/-- Reuse the same selected Reach relation and the same Y assignment. -/
theorem reach_projected_rows {N : Nat} (M : DFA N)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M profileRep (Reach M) group z y last) :
    ProjectedRows M (Reach M) y := by
  intro target p p' hr
  rcases reach_route_predecessor M group z y last h target p p' hr with hs | hp
  · exact Or.inl hs
  · exact Or.inr (route_predecessor_implies_projection M y target p p' hp)

/-- The allocated non-INIT clause: negative Rc, or existing route cells.
INIT is handled separately by reach_initial_iff and the original positive seed. -/
theorem noninitial_projected_clause {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (h : ProjectedRows M rc y)
    (target : Nat) (hnot : target ≠ profileRep 0) (p p' : Fin N) :
    ¬ rc target p p' ∨ ExistingRoute y target p' := by
  classical
  by_cases hr : rc target p p'
  · rcases h target p p' hr with hs | hy
    · exact False.elim (hnot hs.1)
    · exact Or.inr hy
  · exact Or.inl hr

/-- Both facts hold for one unchanged witness. The stronger conjunction in
RoutePredecessor is retained explicitly, not replaced by the projection. -/
theorem full_and_projected_rows {N : Nat} (M : DFA N)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M profileRep (Reach M) group z y last) :
    (∀ target p p', Reach M target p p' →
      Seed M target p p' ∨ RoutePredecessor M y target p p') ∧
      ProjectedRows M (Reach M) y := by
  exact ⟨fun target p p' hr =>
    reach_route_predecessor M group z y last h target p p' hr,
    reach_projected_rows M group z y last h⟩

#print axioms route_predecessor_implies_projection
#print axioms reach_projected_rows
#print axioms noninitial_projected_clause
#print axioms full_and_projected_rows
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RouteProjection
