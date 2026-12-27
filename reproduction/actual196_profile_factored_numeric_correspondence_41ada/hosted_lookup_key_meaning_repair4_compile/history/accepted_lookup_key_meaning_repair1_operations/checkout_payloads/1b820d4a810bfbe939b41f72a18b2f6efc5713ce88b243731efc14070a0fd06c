import P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness

/-! Reverse source-group and route clauses for the existing native profile
collectors. This is a thin application of the accepted canonical witness;
arbitrary old collector assignments need not satisfy the added clauses.
The exact finite targetApplications list and all original finish rows are
reused. No integer variable map or complete DIMACS equivalence is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Semantic value of `NOT SuGroup OR Rc(source_1) OR ...`.
Both DFA coordinates are retained. -/
def GroupReverseClause {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (a b : Fin N) : Prop :=
  ¬ group sources a b ∨ ∃ i ∈ sources, rc i a b

/-- Semantic value of `NOT SuY OR SuZ(application_1) OR ...`,
using exactly the accepted finite route list. -/
def RouteReverseClause {N : Nat}
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (target letter : Nat) (a b : Fin N) : Prop :=
  ¬ y target letter a b ∨
    ∃ application ∈ IncomingProfile.Quotient.Table.targetApplications (target, letter),
      z application.1 application.2 a b

/-- Only the actually allocated SuGroup and SuY families receive rows.
The existing singleton aliases allocate no collector and remain unchanged. -/
structure ReverseCollectorRows {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop) : Prop where
  group_reverse : ∀ sources ∈ IncomingProfile.Quotient.Table.sourceGroups,
    sources.length ≠ 1 → ∀ a b : Fin N,
      GroupReverseClause rc group sources a b
  route_reverse : ∀ target ∈ IncomingProfile.Quotient.Table.targetInputPairs,
    (IncomingProfile.Quotient.Table.targetApplications target).length ≠ 1 →
      ∀ a b : Fin N, RouteReverseClause z y target.1 target.2 a b

private theorem negative_or_iff_imp (p q : Prop) : (¬ p ∨ q) ↔ (p → q) := by
  classical
  constructor
  · intro h hp
    cases h with
    | inl hn => exact False.elim (hn hp)
    | inr hq => exact hq
  · intro h
    by_cases hp : p
    · exact Or.inr (h hp)
    · exact Or.inl hp

theorem group_reverse_clause_iff {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (a b : Fin N) :
    GroupReverseClause rc group sources a b ↔
      (group sources a b → ∃ i ∈ sources, rc i a b) :=
  negative_or_iff_imp _ _

theorem route_reverse_clause_iff {N : Nat}
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (target letter : Nat) (a b : Fin N) :
    RouteReverseClause z y target letter a b ↔
      (y target letter a b →
        ∃ application ∈ IncomingProfile.Quotient.Table.targetApplications (target, letter),
          z application.1 application.2 a b) :=
  negative_or_iff_imp _ _

/-- The accepted canonical definitions satisfy the two reverse clause families
simultaneously. The finite route correspondence is reused, not recomputed. -/
theorem canonical_reverse_rows {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop) :
    ReverseCollectorRows rc (SourceUnion.groupFromRc rc) z
      (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z) := by
  constructor
  · intro sources _ _ a b
    apply (group_reverse_clause_iff rc (SourceUnion.groupFromRc rc) sources a b).2
    intro h
    exact h
  · intro target _ _ a b
    apply (route_reverse_clause_iff z
      (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z)
      target.1 target.2 a b).2
    intro h
    exact (IncomingProfile.Quotient.Table.collectedRoute_iff z target.1 target.2 a b).2 h

/-- Add the reverse rows to the same accepted supported profile/safety witness.
N, K, Rc, Z, last, raw, singleton aliases and all45 original finish sources
are retained. This is an existence theorem, not an implication for an arbitrary
already chosen collector assignment or a complete numeric-CNF theorem. -/
theorem concrete_profile_reverse_witness {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hc : Closed M) (hs : Safe M) :
    CanonicalTail (resetTail M K) K ∧
    ∃ rc : Nat → Fin N → Fin N → Prop,
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
      IncomingProfile.Quotient.Rows (resetTail M K)
        IncomingProfile.Quotient.Table.rep rc (SourceUnion.groupFromRc rc)
        z (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z)
        last ∧
      ProfileSupport K rc (SourceUnion.groupFromRc rc) z
        (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z)
        last ∧
      checkSafetyRows (booleanOfDFA (resetTail M K)) raw = true ∧
      ProfileGuards K rc (SourceUnion.groupFromRc rc) z
        (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z)
        last ∧
      (∀ a m, CutoffGuard K a (raw a m = true)) ∧
      ReverseCollectorRows rc (SourceUnion.groupFromRc rc) z
        (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z) := by
  obtain ⟨htail, rc, z, last, raw, hrows, hsupport, hsafety, hguards, hraw⟩ :=
    concrete_profile_witness M hn hc hs
  exact ⟨htail, rc, z, last, raw, hrows, hsupport, hsafety, hguards, hraw,
    canonical_reverse_rows rc z⟩

#print axioms group_reverse_clause_iff
#print axioms route_reverse_clause_iff
#print axioms canonical_reverse_rows
#print axioms concrete_profile_reverse_witness
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse
