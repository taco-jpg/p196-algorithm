import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileSeparatorCharacterization
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator

/-! The compact reference-DFA clauses characterize least reachability on the
existing canonical Rc carrier under the unchanged direct forward rows.
Only the reference DFA and an unreachable pivot index the clause family.
This is a semantic composition; no numeric clause encoding is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.CompactCharacterization
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every compact clause with a canonical pivot unreachable in its reference
DFA. There is no reference Rc relation in the index of this family. -/
def SatisfiesCompactClauses {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ∀ (reference : DFA N) (pivot : ReachDepth.Cell N),
    pivot ∈ rcCandidates N →
    ¬ Reach reference pivot.1 pivot.2.1 pivot.2.2 →
    Compact.Clause reference pivot M rc

/-- The compact clause family is equivalent to canonical least Reach under
the existing direct rows. Carrier exactness is used only at the selected
pivot; the supported witness for clause validity is the actual Reach relation.
No statement about arbitrary noncarrier Rc values is needed. -/
theorem direct_rows_canonical_exact_iff_compact_clauses
    {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last) :
    Characterization.CanonicalExact M rc ↔ SatisfiesCompactClauses M rc := by
  classical
  constructor
  · intro hexact reference pivot hpivot hunreachable
    have hcuts : CutSupport M (Reach M) :=
      exact_has_cut_support M (Reach M) (fun _ _ _ => Iff.rfl)
    rcases Compact.valid_for_native_DFA reference pivot hpivot hunreachable
        M (Reach M) hcuts with hnegative | hstep
    · exact Or.inl (fun hrc => hnegative ((hexact pivot hpivot).1 hrc))
    · exact Or.inr hstep
  · intro hall c hc
    constructor
    · intro hrc
      apply Classical.byContradiction
      intro hunreachable
      exact (Compact.falsified_by_reference M c rc hrc)
        (hall M c hc hunreachable)
    · intro hreach
      exact reach_subset M rc last hrows hreach

#print axioms direct_rows_canonical_exact_iff_compact_clauses
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.CompactCharacterization
