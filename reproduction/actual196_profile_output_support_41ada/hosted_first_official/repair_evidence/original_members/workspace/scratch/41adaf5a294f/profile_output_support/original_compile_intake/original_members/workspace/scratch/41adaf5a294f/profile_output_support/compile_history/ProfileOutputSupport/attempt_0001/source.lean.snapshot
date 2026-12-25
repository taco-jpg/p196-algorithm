import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness

/-! Canonical output witnesses for the fixed native profile quotient.
The existing least Rc witness, DFA, safety assignment and all original finish
rows are retained. The full output-predecessor conjunction is distinguished
from its weaker zero-new-variable projection. No DIMACS map is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The preceding output coordinate and its actual DFA transition. -/
def OutputPredecessor {N : Nat} (M : DFA N)
    (group : List Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (out : Nat) (a p' : Fin N) : Prop :=
  ∃ b : Fin N, group sources a b ∧ M.step b out = p'

def outputFromRc {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) :
    List Nat → Nat → Fin N → Fin N → Prop :=
  OutputPredecessor M (SourceUnion.groupFromRc rc)

structure OutputReverseRows {N : Nat} (M : DFA N)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop) : Prop where
  output_predecessor : ∀ sources out a p', z sources out a p' →
    OutputPredecessor M group sources out a p'

/-- A weaker clause: NOT Z(s,out,a,p') OR OR_b Group(s,a,b).
The transition conjunct is deliberately absent. This is not the full reverse
output formula and cannot by itself force a genuine output transition. -/
def OutputProjectionClause {N : Nat}
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (out : Nat) (a p' : Fin N) : Prop :=
  ¬ z sources out a p' ∨ ∃ b : Fin N, group sources a b

/-- Exactly the accepted finite output-application domain. -/
structure OutputProjectionRows {N : Nat}
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop) : Prop where
  output_projection :
    ∀ application ∈ IncomingProfile.Quotient.Table.applications,
      ∀ a p' : Fin N,
        OutputProjectionClause group z application.1 application.2 a p'

/-- On a valid application, the chosen output witness is contained in every
old output witness satisfying the same rows. The two input/output coordinates
are not interchanged. -/
theorem canonical_output_subset {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M rep rc group z y last)
    (sources : List Nat) (out : Nat)
    (happ : IncomingProfile.Quotient.Application rep sources out)
    (a p' : Fin N) (hz : outputFromRc M rc sources out a p') :
    z sources out a p' := by
  rcases hz with ⟨b, hg, hd⟩
  rcases hg with ⟨i, hi, hrc⟩
  have hg' := h.collect_sources sources ⟨out, happ⟩ i hi a b hrc
  exact h.output sources out happ a b p' hg' hd

/-- Replace Z by actual source-group output transitions and rebuild Y.
All Rc cells and every original finishing row remain unchanged. -/
theorem canonical_output_rows {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M rep rc group z y last) :
    IncomingProfile.Quotient.Rows M rep rc (SourceUnion.groupFromRc rc)
      (outputFromRc M rc)
      (IncomingProfile.Quotient.routesFromZ rep (outputFromRc M rc)) last := by
  refine ⟨h.initial, ?_, ?_, ?_, ?_, h.short, h.long, h.last_output⟩
  · intro sources _ i hi a b hrc
    exact ⟨i, hi, hrc⟩
  · intro sources out _ a b p' hg hd
    exact ⟨b, hg, hd⟩
  · intro target letter out htr a p' hz
    exact ⟨out, htr, hz⟩
  · intro target letter htarget a p p' hy hin
    rcases hy with ⟨out, htr, hz⟩
    have happ : IncomingProfile.Quotient.Application rep
        (IncomingProfile.Quotient.qSourceSet rep target letter out) out :=
      ⟨target, letter, htr, rfl⟩
    have hz' := canonical_output_subset M rep rc group z y last h
      (IncomingProfile.Quotient.qSourceSet rep target letter out) out happ a p' hz
    exact h.input target letter htarget a p p'
      (h.route target letter out htr a p' hz') hin

theorem output_projection_clause_iff {N : Nat}
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (sources : List Nat) (out : Nat) (a p' : Fin N) :
    OutputProjectionClause group z sources out a p' ↔
      (z sources out a p' → ∃ b : Fin N, group sources a b) := by
  classical
  constructor
  · intro h hz
    rcases h with hn | hg
    · exact False.elim (hn hz)
    · exact hg
  · intro h
    by_cases hz : z sources out a p'
    · exact Or.inr (h hz)
    · exact Or.inl hz

/-- The full predecessor property implies the weaker finite clause family.
No converse, new variable, solver result or complete encoding equivalence is
claimed by this projection. -/
theorem projection_rows_of_reverse {N : Nat} (M : DFA N)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (h : OutputReverseRows M group z) : OutputProjectionRows group z := by
  constructor
  intro application _ a p'
  apply (output_projection_clause_iff group z application.1 application.2 a p').2
  intro hz
  obtain ⟨b, hg, _hd⟩ :=
    h.output_predecessor application.1 application.2 a p' hz
  exact ⟨b, hg⟩

/-- The existing active-coordinate guard only shrinks the canonical output
relation, so each remaining output cell retains its actual predecessor. -/
theorem guarded_output_reverse {N K : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) :
    OutputReverseRows M (SourceUnion.groupFromRc rc)
      (restrictZ K (outputFromRc M rc)) := by
  constructor
  intro sources out a p' hz
  exact hz.2.2

/-- On a valid application, forward rows and reverse support give the exact
output relation, including its original transition conjunct. -/
theorem output_iff_of_rows {N : Nat} (M : DFA N) (rep : Nat → Nat)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M rep rc group z y last)
    (hr : OutputReverseRows M group z)
    (sources : List Nat) (out : Nat)
    (happ : IncomingProfile.Quotient.Application rep sources out)
    (a p' : Fin N) :
    z sources out a p' ↔ OutputPredecessor M group sources out a p' := by
  constructor
  · exact hr.output_predecessor sources out a p'
  · rintro ⟨b, hg, hd⟩
    exact h.output sources out happ a b p' hg hd

/-- Simultaneously supported, canonical and reverse-exact output witnesses
for the same Rc relation. The accepted finite application theorem is reused;
the 248 applications and their singleton aliases are not recomputed. -/
theorem supported_output_rows {N K : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M RcLeastWitness.profileRep
      rc group z y last)
    (hactive : ∀ i a b, rc i a b → a.val < K ∧ b.val < K) :
    ∃ z' : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last' : Nat → Nat → Fin N → Prop,
      IncomingProfile.Quotient.Rows M RcLeastWitness.profileRep rc
        (SourceUnion.groupFromRc rc) z'
        (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z') last' ∧
      ProfileSupport K rc (SourceUnion.groupFromRc rc) z'
        (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z') last' ∧
      CollectorReverse.ReverseCollectorRows rc (SourceUnion.groupFromRc rc) z'
        (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z') ∧
      OutputReverseRows M (SourceUnion.groupFromRc rc) z' ∧
      OutputProjectionRows (SourceUnion.groupFromRc rc) z' ∧
      (∀ application ∈ IncomingProfile.Quotient.Table.applications,
        ∀ a p' : Fin N, z' application.1 application.2 a p' ↔
          OutputPredecessor M (SourceUnion.groupFromRc rc)
            application.1 application.2 a p') := by
  have hc := canonical_output_rows M RcLeastWitness.profileRep rc group z y last h
  obtain ⟨hrows, hsupport⟩ := guarded_collectors M RcLeastWitness.profileRep rc
    (SourceUnion.groupFromRc rc) (outputFromRc M rc)
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep (outputFromRc M rc))
    last hc hactive
  have hr := guarded_output_reverse (K := K) M rc
  refine ⟨restrictZ K (outputFromRc M rc), restrictLast K last,
    hrows, hsupport,
    CollectorReverse.canonical_reverse_rows rc (restrictZ K (outputFromRc M rc)),
    hr, projection_rows_of_reverse M _ _ hr, ?_⟩
  intro application happ a p'
  exact output_iff_of_rows M RcLeastWitness.profileRep rc
    (SourceUnion.groupFromRc rc) (restrictZ K (outputFromRc M rc))
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep
      (restrictZ K (outputFromRc M rc)))
    (restrictLast K last) hrows hr application.1 application.2
    ((IncomingProfile.Quotient.Table.applications_mem_iff application.1 application.2).1
      happ) a p'

/-- Strengthen the same least-Rc witness, preserving INIT-only, active guards,
all45 finishing sources and the original safety assignment. Y is rebuilt from
the chosen Z; its predecessor assertion is proved again against those same
rows, so no witnesses from incompatible existential choices are combined. -/
theorem concrete_profile_output_witness {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hc : Closed M) (hs : Safe M) :
    CanonicalTail (resetTail M K) K ∧
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
      IncomingProfile.Quotient.Rows (resetTail M K) RcLeastWitness.profileRep
        (RcLeastWitness.Reach (resetTail M K))
        (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K)))
        z (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last ∧
      ProfileSupport K (RcLeastWitness.Reach (resetTail M K))
        (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z
        (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last ∧
      checkSafetyRows (booleanOfDFA (resetTail M K)) raw = true ∧
      ProfileGuards K (RcLeastWitness.Reach (resetTail M K))
        (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z
        (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) last ∧
      (∀ a m, CutoffGuard K a (raw a m = true)) ∧
      CollectorReverse.ReverseCollectorRows (RcLeastWitness.Reach (resetTail M K))
        (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z
        (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) ∧
      (∀ a b, RcLeastWitness.Reach (resetTail M K) (RcLeastWitness.profileRep 0) a b ↔
        a = (resetTail M K).start ∧ b = (resetTail M K).start) ∧
      (∀ i a b, RcLeastWitness.Reach (resetTail M K) i a b →
        RcLeastWitness.Seed (resetTail M K) i a b ∨
          RcLeastWitness.RoutePredecessor (resetTail M K)
            (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z) i a b) ∧
      OutputReverseRows (resetTail M K)
        (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z ∧
      OutputProjectionRows
        (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z ∧
      (∀ application ∈ IncomingProfile.Quotient.Table.applications,
        ∀ a p' : Fin N, z application.1 application.2 a p' ↔
          OutputPredecessor (resetTail M K)
            (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K)))
            application.1 application.2 a p') := by
  obtain ⟨htail, z, last, raw, hrows, hsupport, hsafety, _hguards,
      hraw, _hreverse, hinitial, _hpred⟩ :=
    RcLeastWitness.concrete_profile_least_witness M hn hc hs
  obtain ⟨z', last', hrows', hsupport', hreverse', hout', hprojection', hexact'⟩ :=
    supported_output_rows (resetTail M K) (RcLeastWitness.Reach (resetTail M K))
      (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z
      (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z)
      last hrows hsupport.rc_active
  have hrawActive : ∀ a m, raw a m = true → a.val < K := by
    intro a m hp
    rcases hraw a m with ha | hnraw
    · exact ha
    · exact False.elim (hnraw hp)
  have hguards' := guards_of_support (RcLeastWitness.Reach (resetTail M K))
    (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z'
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z')
    last' raw hsupport' hrawActive
  refine ⟨htail, z', last', raw, hrows', hsupport', hsafety,
    hguards'.1, hraw, hreverse', hinitial, ?_, hout', hprojection', hexact'⟩
  intro i a b hr
  exact RcLeastWitness.reach_route_predecessor (resetTail M K)
    (SourceUnion.groupFromRc (RcLeastWitness.Reach (resetTail M K))) z'
    (IncomingProfile.Quotient.routesFromZ RcLeastWitness.profileRep z')
    last' hrows' i a b hr

#print axioms canonical_output_subset
#print axioms canonical_output_rows
#print axioms output_projection_clause_iff
#print axioms projection_rows_of_reverse
#print axioms guarded_output_reverse
#print axioms output_iff_of_rows
#print axioms supported_output_rows
#print axioms concrete_profile_output_witness
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport
