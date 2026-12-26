import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules

/-! One original-clause assignment also interprets the existing physical Rc/d pool.
UNCOMPILED source. The pool, its finite evidence, the original numeric label map,
and exact checked-rule clause coverage remain explicit inputs. No current Python
snapshot, complete modern native formula, or solver assignment is asserted.
The original Rc relation is only the representative expansion of the SAME
supported quotient relation; CutSupport is never assumed for that expansion.
No fresh ID or different DFA is introduced; both conclusions use one assignment. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool.OriginalAssignment
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original forty-five-state clause language sees the existing quotient
relation through its accepted representative map. -/
def liftRc {N : Nat} (rc : Nat → Fin N → Fin N → Prop) :
    Nat → Fin N → Fin N → Prop :=
  fun i a b => rc (profileRep i) a b

/-- Exact typed meanings of the two physical key families. Rc retains the
canonical native index and ordered a,b coordinates; d retains a,letter,target. -/
def originalAtom {N : Nat} : NativeKey N → NativeCNF.Atom N
  | .rc index a b => .rc index.val a b
  | .d a letter successor => .d a letter successor

/-- Compatibility with the SAME label map used for the original numeric CNF.
This is a concrete lookup condition on the retained pool, not an assertion
that an arbitrary positive injective ID map labels the actual encoder. -/
def PoolLabelAgreement {N : Nat} (pool : List (PhysicalKey × Nat))
    (label : Nat → NativeCNF.Atom N) : Prop :=
  ∀ key : NativeKey N,
    label (lookupId pool (physicalKey key)) = originalAtom key

/-- Use the original seven-family semantic assignment at every integer ID.
The same x witness and assignment serve both the original clauses and cuts. -/
noncomputable def originalAssignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (label : Nat → NativeCNF.Atom N) : Nat → Bool :=
  NativeCNF.truthAssignment (NativeCNF.Meaning M (liftRc rc) x) ∘ label

/-- The actual pool lookup and canonical representative equality establish the
previously explicit Rc/d Interpretation premise for the original assignment. -/
theorem original_assignment_interprets_pool {N top : Nat}
    (pool : List (PhysicalKey × Nat)) (evidence : PoolEvidence N top pool)
    (label : Nat → NativeCNF.Atom N) (hlabels : PoolLabelAgreement pool label)
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) :
    Interpretation (existingIds pool evidence)
      (originalAssignment M rc x label) (booleanOfDFA M) rc := by
  classical
  refine ⟨?_, ?_⟩
  · intro index a b
    change NativeCNF.truthAssignment (NativeCNF.Meaning M (liftRc rc) x)
      (label (lookupId pool (physicalKey (.rc index a b)))) = true ↔
        rc index.val.val a b
    rw [hlabels (.rc index a b)]
    simp only [NativeCNF.truthAssignment, originalAtom, NativeCNF.Meaning,
      liftRc, index.property, decide_eq_true_eq]
  · intro a letter successor
    change NativeCNF.truthAssignment (NativeCNF.Meaning M (liftRc rc) x)
      (label (lookupId pool (physicalKey (.d a letter successor)))) =
        (booleanOfDFA M).d a letter successor
    rw [hlabels (.d a letter successor)]
    by_cases hstep : M.step a letter.val = successor
    · simp [NativeCNF.truthAssignment, originalAtom, NativeCNF.Meaning,
        booleanOfDFA, hstep]
    · simp [NativeCNF.truthAssignment, originalAtom, NativeCNF.Meaning,
        booleanOfDFA, hstep]

/-- Original checked-rule CNF and every certified physical compact clause hold
on one explicit assignment. Accepted direct/source-union/native translations
supply only the old auxiliary x witness; M and rc are not replaced.
The exact relabel equality covers the supplied original-clause component.
Additional live clause families and the actual pool snapshot still require
their own coverage and same-assignment evidence. -/
theorem direct_rows_original_cnf_and_checked_cuts {N top : Nat}
    (pool : List (PhysicalKey × Nat)) (evidence : PoolEvidence N top pool)
    (label : Nat → NativeCNF.Atom N) (hlabels : PoolLabelAgreement pool label)
    (M : DFA N) (hsafe : Safe M)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows M (liftRc rc) last)
    (hcuts : CutSupport M rc)
    (facts : NativeCNF.Facts) (hfacts : NativeCNF.FactsSound M facts)
    (rules : List (NativeCNF.Rule N))
    (hchecked_rules : rules.all (NativeCNF.Rule.check facts) = true)
    (cnf : Std.Sat.CNF Nat)
    (hcoverage : cnf.relabel label = rules.map NativeCNF.Rule.clause) :
    ∃ x : Nat → Nat → Fin N → Fin N → Prop,
      NativeClosureRows M (liftRc rc) x ∧
      Std.Sat.CNF.Sat (originalAssignment M rc x label) cnf ∧
      Interpretation (existingIds pool evidence)
        (originalAssignment M rc x label) (booleanOfDFA M) rc ∧
      ∀ (reference : DFA N) (cells : List (ReachDepth.Cell N)) (pivot : Pivot N),
        checkCertificate reference cells pivot = true →
        ClauseHolds (originalAssignment M rc x label)
          (physicalClause pool reference pivot) := by
  classical
  obtain ⟨group, z, y, hsource⟩ :=
    IncomingProfile.source_union_of_direct M (liftRc rc) last hrows
  obtain ⟨x, hnative⟩ :=
    (SourceUnion.native_iff_source_union M (liftRc rc)).2
      ⟨group, z, y, last, hsource⟩
  have hinterpretation :
      Interpretation (existingIds pool evidence)
        (originalAssignment M rc x label) (booleanOfDFA M) rc :=
    original_assignment_interprets_pool pool evidence label hlabels M rc x
  refine ⟨x, hnative, ?_, hinterpretation, ?_⟩
  · change cnf.eval
      (NativeCNF.truthAssignment (NativeCNF.Meaning M (liftRc rc) x) ∘ label) = true
    rw [← Std.Sat.CNF.eval_relabel label
      (NativeCNF.truthAssignment (NativeCNF.Meaning M (liftRc rc) x)) cnf,
      hcoverage]
    exact NativeCNF.checked_rules_sat M hsafe (liftRc rc) x hnative
      facts hfacts rules hchecked_rules
  · intro reference cells pivot hchecked
    rw [physical_clause_is_numeric pool evidence reference pivot]
    apply (numeric_clause_iff (existingIds pool evidence)
      (originalAssignment M rc x label) (booleanOfDFA M)
      (booleanOfDFA_oneHot M) rc hinterpretation reference pivot).2
    have hpivot : cell pivot ∈ rcCandidates N := by
      apply List.mem_filter.mpr
      refine ⟨separatorAcceptedMemVertices (cell pivot) pivot.1.val.isLt, ?_⟩
      simpa only [cell, decide_eq_true_eq] using pivot.1.property
    have hsemantic := valid_for_native_DFA reference (cell pivot) hpivot
      (checked_certificate_unreachable reference cells pivot hchecked) M rc hcuts
    rcases hsemantic with hnegative | ⟨a, letter, hdifferent⟩
    · exact Or.inl hnegative
    · refine Or.inr ⟨a, letter, ?_⟩
      intro hequal
      exact hdifferent
        ((booleanOfDFA_step M a letter.val letter.isLt).symm.trans hequal)

#print axioms original_assignment_interprets_pool
#print axioms direct_rows_original_cnf_and_checked_cuts
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool.OriginalAssignment
