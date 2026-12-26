import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ReachableCutoffLowerBound

/-! One simultaneous witness for the four prospective native additions.
The least Rc relation, canonical output Z, rebuilt route Y, safety assignment
and all original rows come from a single chosen output-support witness.
The cutoff theorem constrains the same K without selecting another witness.
No numeric variable map, DIMACS equivalence or invariant existence is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The predicates needed by the four additions, attached to one unchanged
normalized/reset DFA. Full predecessor facts are retained alongside the two
weaker projected clauses. The original Rows structure retains all45 finishes. -/
structure JointRows {N : Nat} (M : DFA N) (K : Nat)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (raw : Fin N → MonitorState → Bool) : Prop where
  cutoff_lower_bound : 21 ≤ K
  canonical_tail : CanonicalTail M K
  original_rows : IncomingProfile.Quotient.Rows M RcLeastWitness.profileRep
    (RcLeastWitness.Reach M) (SourceUnion.groupFromRc (RcLeastWitness.Reach M))
    z (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last
  active_support : ProfileSupport K (RcLeastWitness.Reach M)
    (SourceUnion.groupFromRc (RcLeastWitness.Reach M)) z
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last
  original_safety : checkSafetyRows (booleanOfDFA M) raw = true
  profile_guards : ProfileGuards K (RcLeastWitness.Reach M)
    (SourceUnion.groupFromRc (RcLeastWitness.Reach M)) z
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last
  raw_guards : ∀ a m, CutoffGuard K a (raw a m = true)
  collector_reverse : CollectorReverse.ReverseCollectorRows (RcLeastWitness.Reach M)
    (SourceUnion.groupFromRc (RcLeastWitness.Reach M)) z
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z)
  init_only : ∀ a b, RcLeastWitness.Reach M (RcLeastWitness.profileRep 0) a b ↔
    a = M.start ∧ b = M.start
  full_rc_predecessor : ∀ i a b, RcLeastWitness.Reach M i a b →
    RcLeastWitness.Seed M i a b ∨ RcLeastWitness.RoutePredecessor M
      (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) i a b
  projected_rc : RcLeastWitness.RouteProjection.ProjectedRows M
    (RcLeastWitness.Reach M)
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z)
  full_output_predecessor : OutputSupport.OutputReverseRows M
    (SourceUnion.groupFromRc (RcLeastWitness.Reach M)) z
  projected_output : OutputSupport.OutputProjectionRows
    (SourceUnion.groupFromRc (RcLeastWitness.Reach M)) z
  exact_valid_output : ∀ application ∈ IncomingProfile.Quotient.Table.applications,
    ∀ a p' : Fin N, z application.1 application.2 a p' ↔
      OutputSupport.OutputPredecessor M
        (SourceUnion.groupFromRc (RcLeastWitness.Reach M))
        application.1 application.2 a p'

/-- The original Closed, Safe, seed196 and reachable-normal hypotheses give
one simultaneous assignment for cutoff21, INIT-only, Rc-to-Y projection and
Z-to-group projection. In particular, independently chosen existential
collector witnesses are never combined in this result. -/
theorem concrete_strengthened_witness {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
      JointRows (resetTail M K) K z last raw := by
  obtain ⟨htail, z, last, raw, hrows, hsupport, hsafety, hguards,
      hraw, hreverse, hinitial, hpred, hout, hprojection, hexact⟩ :=
    OutputSupport.concrete_profile_output_witness M hn hc hs
  have hroute := RcLeastWitness.RouteProjection.reach_projected_rows (resetTail M K)
    (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last hrows
  exact ⟨z, last, raw,
    ReachableCutoffLowerBound.twenty_one_reachable_states M hn hc hs hseed,
    htail, hrows, hsupport, hsafety, hguards, hraw, hreverse,
    hinitial, hpred, hroute, hout, hprojection, hexact⟩

#print axioms concrete_strengthened_witness
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness
