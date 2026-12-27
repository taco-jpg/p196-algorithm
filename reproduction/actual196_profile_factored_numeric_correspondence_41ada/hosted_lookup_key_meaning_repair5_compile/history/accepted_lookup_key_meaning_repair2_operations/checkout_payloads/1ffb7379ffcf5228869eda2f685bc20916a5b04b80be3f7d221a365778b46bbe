import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutSeparator

/-! Exactness on the finite canonical Rc carrier through all reference separators.
This composes the fixed-start separator with the original forward rows.
There is no DIMACS allocator, finite reference enumeration, or P196 conclusion.
Source preparation only: actual compilation and imported audits remain pending. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Characterization
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The three literal families of the existing reference separator. -/
def SeparatorClause {N : Nat} (reference : DFA N)
    (referenceRc : Nat → Fin N → Fin N → Prop)
    (pivot : ReachDepth.Cell N) (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ¬ rc pivot.1 pivot.2.1 pivot.2.2 ∨
    (∃ c, c ∈ falseRcKeys referenceRc ∧ rc c.1 c.2.1 c.2.2) ∨
    (∃ d, d ∈ falseStepKeys reference ∧ M.step d.1 d.2.1 = d.2.2)

/-- All original reference separators, with their actual defect premises. -/
def SatisfiesSeparators {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ∀ (reference : DFA N) (referenceRc : Nat → Fin N → Fin N → Prop)
    (pivot : ReachDepth.Cell N),
    pivot ∈ rcCandidates N →
    referenceRc pivot.1 pivot.2.1 pivot.2.2 →
    ¬ Reach reference pivot.1 pivot.2.1 pivot.2.2 →
    SeparatorClause reference referenceRc pivot M rc

/-- Only the same finite canonical cells that have original numeric Rc keys. -/
def CanonicalExact {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ∀ c, c ∈ rcCandidates N → (rc c.1 c.2.1 c.2.2 ↔ Reach M c.1 c.2.1 c.2.2)

/-- Instantiating the reference with the current assignment excludes every
spurious true canonical cell. No forward-row premise is needed here. -/
theorem separators_subset_on_carrier {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (hseparators : SatisfiesSeparators M rc) :
    ∀ c, c ∈ rcCandidates N → rc c.1 c.2.1 c.2.2 → Reach M c.1 c.2.1 c.2.2 := by
  classical
  intro c hc hrc
  apply Classical.byContradiction
  intro hnot
  exact (separator_falsified_by_reference M rc c hrc)
    (hseparators M rc c hc hrc hnot)

/-- Canonical exactness suffices: values at noncanonical or out-of-range
indices cannot enter any existing separator literal. -/
theorem canonical_exact_satisfies_separators {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (hexact : CanonicalExact M rc) : SatisfiesSeparators M rc := by
  classical
  intro reference referenceRc pivot hpivot htrue hunreachable
  have hcuts : CutSupport M (Reach M) :=
    exact_has_cut_support M (Reach M) (fun _ _ _ => Iff.rfl)
  rcases separator_valid_for_native_DFA reference referenceRc pivot hpivot
      htrue hunreachable M (Reach M) hcuts with hnegative | hpositive | hstep
  · exact Or.inl (fun hp => hnegative ((hexact pivot hpivot).1 hp))
  · obtain ⟨c, hc, hreach⟩ := hpositive
    have hcarrier : c ∈ rcCandidates N := by
      have hfiltered :
          c ∈ (rcCandidates N).filter
            (fun c => decide (¬ referenceRc c.1 c.2.1 c.2.2)) := hc
      exact (List.mem_filter.mp hfiltered).1
    exact Or.inr (Or.inl ⟨c, hc, (hexact c hcarrier).2 hreach⟩)
  · exact Or.inr (Or.inr hstep)

/-- Under the unchanged direct rows, the reference-separator family is
equivalent to exact canonical least reachability. No rank variables are needed
in this semantic statement; no executable enumeration is asserted. -/
theorem direct_rows_canonical_exact_iff_separators {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last) :
    CanonicalExact M rc ↔ SatisfiesSeparators M rc := by
  constructor
  · exact canonical_exact_satisfies_separators M rc
  · intro hseparators c hc
    exact ⟨separators_subset_on_carrier M rc hseparators c hc,
      fun hreach => reach_subset M rc last hrows hreach⟩

#print axioms separators_subset_on_carrier
#print axioms canonical_exact_satisfies_separators
#print axioms direct_rows_canonical_exact_iff_separators
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Characterization
