import P196.Certificates.Encoding.DecimalColumnEncoding.KnownRootControl

/-!
Exact compact clause from the rejected original-Reach interpretation.

Model SHA256: cfa4fe50d0000268d2b15c24ca6971ef8117cf78f2ac1f44f53950a7df368482
Model size: 489249 bytes.  Top-level conjunction: 85 children.
Zero-based child index: 1.  Exact SMT-LIB clause: (not D).

The external AST extraction is preserved separately in compact_clause.json.
This file checks the translated clause and its obstruction to induction; it
does not parse or certify the complete exported solver model.
-/

namespace RejectedStartedClause

open DecimalColumnReachability

def clause (_A _B _C : BitVec 72) (D : Bool) : Bool := !D

theorem independent_of_packed_carries (a b c a' b' c' : BitVec 72) (started : Bool) :
    clause a b c started = clause a' b' c' started := rfl

theorem accepts_root :
    clause 0 314824432191309680913 314824432191309680913 false = true := by
  decide +kernel

theorem rejects_known_destination :
    clause 314824432191309680913 1259297728765238723652 0 true = false := by
  decide +kernel

/-- No inductive predicate containing the root can imply this exported conjunct. -/
theorem no_inductive_refinement
    (invariant : Bool → Interface 72 → Prop)
    (initial : invariant false (root KnownRootControl.growth))
    (entails_clause : ∀ started state, invariant started state →
      clause 0 0 0 started = true) :
    ¬ (∀ started source target column,
      invariant started source →
      ColumnStep KnownRootControl.growth source target column →
      (started = false → ∀ t, 0 < (column t).val) →
      invariant true target) := by
  intro preserved
  have h := KnownRootControl.accepted_by_inductive_invariant invariant initial preserved
  have bad := entails_clause true KnownRootControl.destination h
  change false = true at bad
  cases bad

#print axioms accepts_root
#print axioms rejects_known_destination
#print axioms no_inductive_refinement

end RejectedStartedClause
