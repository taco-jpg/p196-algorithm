import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactCertificateCompleteness

/-! Checked integer-clause characterization of the existing canonical Rc IDs.
SOURCE PREPARATION ONLY: pending dependencies and this module require their
original Lean acceptance before this result can be claimed.
The same OneHot DFA, assignment, existing-ID map, Rc and DirectRows are retained.
The forward direction transports only the interpretation of canonical Rc atoms
to actual Reach; it assumes no support for arbitrary noncanonical Rc values.
No full native-CNF equivalence, runtime improvement or P196 resolution follows. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CheckedCharacterization
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The complete family of numeric clauses authorized by the unchanged finite
Boolean certificate checker. No external producer is trusted by this definition. -/
def SatisfiesCheckedClauses {N : Nat} (ids : ExistingIds N)
    (assignment : Nat → Bool) : Prop :=
  ∀ (reference : DFA N) (cells : List (ReachDepth.Cell N)) (pivot : Pivot N),
    checkCertificate reference cells pivot = true →
    ClauseHolds assignment (numericClause ids reference pivot)

/-- Exactness on every actual canonical Rc ID is equivalent to satisfaction
of every checked numeric clause. The relation outside the canonical ID carrier
is unrestricted. No CutSupport premise is imposed on the original raw Rc. -/
theorem direct_rows_exact_iff_checked_numeric_clauses
    {N : Nat} (ids : ExistingIds N) (assignment : Nat → Bool)
    (B : Encoding.BooleanDFA N) (honehot : B.OneHot)
    (rc : Nat → Fin N → Fin N → Prop)
    (hinterpretation : Interpretation ids assignment B rc)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows B.toDFA
      (fun i => rc (profileRep i)) last) :
    (∀ pivot : Pivot N,
      rc (cell pivot).1 (cell pivot).2.1 (cell pivot).2.2 ↔
        Reach B.toDFA (cell pivot).1 (cell pivot).2.1 (cell pivot).2.2) ↔
      SatisfiesCheckedClauses ids assignment := by
  classical
  constructor
  · intro hexact reference cells pivot hchecked
    have hleastInterpretation :
        Interpretation ids assignment B (Reach B.toDFA) := by
      constructor
      · intro index a b
        exact (hinterpretation.rc_atom index a b).trans
          (hexact (index, (a, b)))
      · exact hinterpretation.transition_atom
    have hleastSupport : CutSupport B.toDFA (Reach B.toDFA) :=
      exact_has_cut_support B.toDFA (Reach B.toDFA) (fun _ _ _ => Iff.rfl)
    exact checked_numeric_clause_valid ids assignment B honehot
      (Reach B.toDFA) hleastInterpretation reference cells pivot hchecked
      hleastSupport
  · intro hall pivot
    constructor
    · intro hrc
      apply Classical.byContradiction
      intro hunreachable
      obtain ⟨cells, _hcarrier, hchecked, hfalse, _hvalid⟩ :=
        CertificateCompleteness.overmarked_numeric_separation
          ids assignment B honehot rc hinterpretation last hrows
          pivot hrc hunreachable
      exact hfalse (hall B.toDFA cells pivot hchecked)
    · intro hreach
      exact reach_subset B.toDFA rc last hrows hreach

#print axioms direct_rows_exact_iff_checked_numeric_clauses
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CheckedCharacterization
