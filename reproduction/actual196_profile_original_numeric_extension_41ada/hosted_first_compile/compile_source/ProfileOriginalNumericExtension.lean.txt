import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause

/-! One signed-ID assignment extends the same original-invariant witness.
The existing ID map is positive and injective. Only its Rc/d image is changed;
the prior assignment is retained outside that image. Every checked compact
numeric clause holds simultaneously for the same selected least Reach.
UNCOMPILED source. This does not assert full native-CNF correspondence or
preservation of arbitrary clauses whose variables lie inside the Rc/d image. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness.NumericExtension
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
open AnchoredSuccessorOrder TwentyOneStateLowerBound
open RcLeastWitness StrengthenedWitness StrengthenedWitness.TransitionImage
open RcLeastWitness.CutExactness.FiniteClause.Separator
open RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private noncomputable def keyValue {N : Nat} (B : Encoding.BooleanDFA N)
    (rc : Nat → Fin N → Fin N → Prop) : NativeKey N → Bool := by
  classical
  exact fun key => match key with
    | .rc index a b => decide (rc index.val.val a b)
    | .d a letter successor => B.d a letter successor

noncomputable def assignExisting {N : Nat} (ids : ExistingIds N)
    (B : Encoding.BooleanDFA N) (rc : Nat → Fin N → Fin N → Prop)
    (prior : Nat → Bool) : Nat → Bool := by
  classical
  exact fun n =>
    if h : ∃ key : NativeKey N, ids.value key = n then
      keyValue B rc (Classical.choose h)
    else prior n

private theorem assignExisting_at_key {N : Nat} (ids : ExistingIds N)
    (B : Encoding.BooleanDFA N) (rc : Nat → Fin N → Fin N → Prop)
    (prior : Nat → Bool) (key : NativeKey N) :
    assignExisting ids B rc prior (ids.value key) = keyValue B rc key := by
  classical
  have hex : ∃ chosen : NativeKey N, ids.value chosen = ids.value key :=
    ⟨key, rfl⟩
  unfold assignExisting
  rw [dif_pos hex]
  exact congrArg (keyValue B rc)
    (ids.injective _ _ (Classical.choose_spec hex))

private theorem assignExisting_interpretation {N : Nat} (ids : ExistingIds N)
    (B : Encoding.BooleanDFA N) (rc : Nat → Fin N → Fin N → Prop)
    (prior : Nat → Bool) :
    Interpretation ids (assignExisting ids B rc prior) B rc := by
  classical
  refine ⟨?_, ?_⟩
  · intro index a b
    rw [assignExisting_at_key ids B rc prior (.rc index a b)]
    change decide (rc index.val.val a b) = true ↔ rc index.val.val a b
    simp only [decide_eq_true_eq]
  · intro a letter successor
    rw [assignExisting_at_key ids B rc prior (.d a letter successor)]
    rfl

private theorem assignExisting_outside {N : Nat} (ids : ExistingIds N)
    (B : Encoding.BooleanDFA N) (rc : Nat → Fin N → Fin N → Prop)
    (prior : Nat → Bool) (n : Nat)
    (houtside : ∀ key : NativeKey N, ids.value key ≠ n) :
    assignExisting ids B rc prior n = prior n := by
  classical
  have hnone : ¬ ∃ key : NativeKey N, ids.value key = n := by
    rintro ⟨key, hequal⟩
    exact houtside key hequal
  simp only [assignExisting, dif_neg hnone]

/-- The original invariant assumptions produce one same-N semantic native
witness and one interpreted signed-ID assignment satisfying every checked
compact numeric clause. All IDs outside the Rc/d image retain prior values. -/
theorem original_invariant_has_checked_numeric_extension {N : Nat}
    (ids : ExistingIds N) (prior : Nat → Bool) (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA N, ∃ K : Nat, ∃ hN : 20 ≤ N,
    ∃ seen : Nat → Fin N → Prop,
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
    ∃ assignment : Nat → Bool,
      Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabelsN R ∧ ReachableNormal R K ∧
      PrefixSeenConstraints (anchoredSuccessor R hN) seen ∧
      (∀ w : Agent107.FoldedTransducer.Word, (∀ a ∈ w.pairs, a < 19) →
        (R.accepts w ↔ M.accepts w)) ∧
      JointRows R K z last raw ∧
      ImageDefinitionRows R (imageOfDFA R) ∧
      ImageProjectionRows (Reach R) z (imageOfDFA R) ∧
      CutExactness.CutSupport R (Reach R) ∧
      (∀ (reference : DFA N) (pivot : ReachDepth.Cell N),
        pivot ∈ rcCandidates N →
        ¬ Reach reference pivot.1 pivot.2.1 pivot.2.2 →
        Compact.Clause reference pivot R (Reach R)) ∧
      (booleanOfDFA R).OneHot ∧
      Interpretation ids assignment (booleanOfDFA R) (Reach R) ∧
      (∀ (reference : DFA N) (cells : List (ReachDepth.Cell N))
        (pivot : Pivot N), checkCertificate reference cells pivot = true →
        ClauseHolds assignment (numericClause ids reference pivot)) ∧
      (∀ n : Nat, (∀ key : NativeKey N, ids.value key ≠ n) →
        assignment n = prior n) := by
  classical
  obtain ⟨R, K, hN, seen, z, last, raw, hclosed, hsafe, hseedR,
      hlabels, hnormal, hseen, hlanguage, hjoint, himage, hprojection,
      hcuts, hfamily⟩ :=
    original_invariant_has_compact_native_witness M hc hs hseed
  let assignment : Nat → Bool :=
    assignExisting ids (booleanOfDFA R) (Reach R) prior
  have hinterpretation :
      Interpretation ids assignment (booleanOfDFA R) (Reach R) :=
    assignExisting_interpretation ids (booleanOfDFA R) (Reach R) prior
  refine ⟨R, K, hN, seen, z, last, raw, assignment,
    hclosed, hsafe, hseedR, hlabels, hnormal, hseen, hlanguage,
    hjoint, himage, hprojection, hcuts, hfamily,
    booleanOfDFA_oneHot R, hinterpretation, ?_, ?_⟩
  · intro reference cells pivot hchecked
    apply (numeric_clause_iff ids assignment (booleanOfDFA R)
      (booleanOfDFA_oneHot R) (Reach R) hinterpretation reference pivot).2
    have hpivot : cell pivot ∈ rcCandidates N := by
      apply List.mem_filter.mpr
      refine ⟨separatorAcceptedMemVertices (cell pivot) pivot.1.val.isLt, ?_⟩
      simpa only [cell, decide_eq_true_eq] using pivot.1.property
    have hunreachable :=
      checked_certificate_unreachable reference cells pivot hchecked
    rcases hfamily reference (cell pivot) hpivot hunreachable with
      hnegative | ⟨a, letter, hdifferent⟩
    · exact Or.inl hnegative
    · refine Or.inr ⟨a, letter, ?_⟩
      intro hequal
      exact hdifferent
        ((booleanOfDFA_step R a letter.val letter.isLt).symm.trans hequal)
  · intro n houtside
    exact assignExisting_outside ids (booleanOfDFA R) (Reach R) prior n houtside

#print axioms original_invariant_has_checked_numeric_extension
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness.NumericExtension
