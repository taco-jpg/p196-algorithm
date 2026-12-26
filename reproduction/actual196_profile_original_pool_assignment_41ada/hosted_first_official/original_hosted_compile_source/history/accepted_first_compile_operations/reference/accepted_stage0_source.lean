import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause

/-! Finite certificate completeness for canonical least-reachability separation.
This new source is UNCOMPILED and its Numeric direct import is still pending.
The finite witness is a classical filter of the existing canonical carrier.
No completeness of a Python certificate producer, native enablement, runtime
speedup, full-CNF equivalence, or conclusion about P196 is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CertificateCompleteness
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- One finite mathematical witness; no executable reachability producer is
identified with this classical filter. The Boolean checker stays unchanged. -/
noncomputable def reachableCells {N : Nat} (reference : DFA N) :
    List (ReachDepth.Cell N) := by
  classical
  exact (rcCandidates N).filter (fun c =>
    decide (Reach reference c.1 c.2.1 c.2.2))

private theorem mem_reachableCells {N : Nat} (reference : DFA N)
    (c : ReachDepth.Cell N) :
    c ∈ reachableCells reference ↔
      c ∈ rcCandidates N ∧ Reach reference c.1 c.2.1 c.2.2 := by
  classical
  simp only [reachableCells, List.mem_filter, decide_eq_true_eq]

private theorem fixed_cell_mem_carrier {N : Nat} (c : ReachDepth.Cell N)
    (hbound : c.1 < 45) (hfixed : profileRep c.1 = c.1) :
    c ∈ rcCandidates N := by
  classical
  apply List.mem_filter.mpr
  refine ⟨separatorAcceptedMemVertices c hbound, ?_⟩
  simpa only [decide_eq_true_eq] using hfixed

private theorem reachable_cells_closed {N : Nat} (reference : DFA N) :
    ClosedCertificate reference (reachableCells reference) := by
  constructor
  · apply (mem_reachableCells reference
      (profileRep 0, (reference.start, reference.start))).2
    refine ⟨fixed_cell_mem_carrier _ ?_ ?_, Reach.initial⟩
    · exact IncomingProfile.Quotient.Table.rep_retraction.bounded 0 (by decide)
    · exact IncomingProfile.Quotient.Table.rep_retraction.idempotent 0 (by decide)
  · intro c hc row hrow hsource
    rcases row with ⟨⟨target, letter⟩, ⟨sources, out⟩⟩
    obtain ⟨htr, hsources⟩ :=
      (IncomingProfile.Quotient.Table.routeRows_mem_iff
        target letter out sources).1 hrow
    change c.1 ∈ sources at hsource
    rw [hsources] at hsource
    obtain ⟨i, hi, hnative, hrep⟩ :=
      (IncomingProfile.Quotient.qSourceSet_mem_iff profileRep
        c.1 target letter out).1 hsource
    have hprevious : Reach reference (profileRep i) c.2.1 c.2.2 := by
      rw [hrep]
      exact ((mem_reachableCells reference c).1 hc).2
    apply (mem_reachableCells reference
      (nextCell reference c ((target, letter), (sources, out)))).2
    constructor
    · exact fixed_cell_mem_carrier _ htr.1 htr.2.1
    · change Reach reference target
        (reference.step c.2.1 letter) (reference.step c.2.2 out)
      have hnext := Reach.step hi htr.2.2.1 hnative hprevious
      simpa only [htr.2.1] using hnext

/-- Every unreachable canonical pivot has a successful finite check. The
certificate keeps the original seed, quotient row, and both DFA transitions. -/
theorem check_certificate_complete {N : Nat} (reference : DFA N)
    (pivot : Pivot N)
    (hunreachable : ¬ Reach reference (cell pivot).1
      (cell pivot).2.1 (cell pivot).2.2) :
    checkCertificate reference (reachableCells reference) pivot = true := by
  have hclosed := reachable_cells_closed reference
  have hexcluded : cell pivot ∉ reachableCells reference := by
    intro hmember
    exact hunreachable ((mem_reachableCells reference (cell pivot)).1 hmember).2
  simpa only [checkCertificate, ClosedCertificate, Bool.and_eq_true,
    List.all_eq_true, boolImplies_iff, decide_eq_true_eq] using
    And.intro hclosed hexcluded

/-- The existing checker is complete for unreachable canonical pivots when
the finite certificate is existentially supplied on the canonical carrier. -/
theorem finite_certificate_iff_unreachable {N : Nat} (reference : DFA N)
    (pivot : Pivot N) :
    (∃ cells : List (ReachDepth.Cell N),
      (∀ c ∈ cells, c ∈ rcCandidates N) ∧
      checkCertificate reference cells pivot = true) ↔
      ¬ Reach reference (cell pivot).1 (cell pivot).2.1 (cell pivot).2.2 := by
  constructor
  · rintro ⟨cells, _hcarrier, hchecked⟩
    exact checked_certificate_unreachable reference cells pivot hchecked
  · intro hunreachable
    refine ⟨reachableCells reference, ?_,
      check_certificate_complete reference pivot hunreachable⟩
    intro c hc
    exact ((mem_reachableCells reference c).1 hc).1

/-- Lazy separation of an overmarked canonical pivot. The finite certificate
is contained in the SAME raw Rc relation supplied with the reference's direct
rows. Its clause is false in that reference assignment, while validity is
stated separately for each correctly interpreted CutSupport witness. In
particular, CutSupport is never assumed for the overmarked raw Rc relation. -/
theorem overmarked_numeric_separation {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) (reference : Encoding.BooleanDFA N)
    (honehot : reference.OneHot) (rc : Nat → Fin N → Fin N → Prop)
    (hinterpretation : Interpretation ids assignment reference rc)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows reference.toDFA
      (fun i => rc (profileRep i)) last)
    (pivot : Pivot N)
    (hovermarked : rc (cell pivot).1 (cell pivot).2.1 (cell pivot).2.2)
    (hunreachable : ¬ Reach reference.toDFA (cell pivot).1
      (cell pivot).2.1 (cell pivot).2.2) :
    ∃ cells : List (ReachDepth.Cell N),
      (∀ c ∈ cells, c ∈ rcCandidates N ∧ rc c.1 c.2.1 c.2.2) ∧
      checkCertificate reference.toDFA cells pivot = true ∧
      ¬ ClauseHolds assignment (numericClause ids reference.toDFA pivot) ∧
      (∀ (candidate : Encoding.BooleanDFA N)
          (_candidate_onehot : candidate.OneHot)
          (candidateRc : Nat → Fin N → Fin N → Prop)
          (candidateAssignment : Nat → Bool),
        Interpretation ids candidateAssignment candidate candidateRc →
        CutSupport candidate.toDFA candidateRc →
        ClauseHolds candidateAssignment
          (numericClause ids reference.toDFA pivot)) := by
  have hchecked := check_certificate_complete reference.toDFA pivot hunreachable
  refine ⟨reachableCells reference.toDFA, ?_, hchecked, ?_, ?_⟩
  · intro c hc
    have hmember := (mem_reachableCells reference.toDFA c).1 hc
    exact ⟨hmember.1, reach_subset reference.toDFA rc last hrows hmember.2⟩
  · apply numeric_clause_rejects_reference ids assignment reference.toDFA pivot
    · exact (hinterpretation.rc_atom pivot.1 pivot.2.1 pivot.2.2).2 hovermarked
    · intro a letter
      rw [hinterpretation.transition_atom, reference.transition_iff honehot]
  · intro candidate candidate_onehot candidateRc candidateAssignment
      candidate_interpretation candidate_support
    exact checked_numeric_clause_valid ids candidateAssignment candidate
      candidate_onehot candidateRc candidate_interpretation reference.toDFA
      (reachableCells reference.toDFA) pivot hchecked candidate_support

#print axioms check_certificate_complete
#print axioms finite_certificate_iff_unreachable
#print axioms overmarked_numeric_separation
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CertificateCompleteness
