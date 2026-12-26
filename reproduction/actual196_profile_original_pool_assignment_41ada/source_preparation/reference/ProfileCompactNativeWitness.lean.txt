import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator

/-! Same-state-count compact-clause extension of an original P196 invariant.
The accepted joint normal form is chosen once, then its same reset DFA and
least Reach relation receive the accepted JointRows, image rows, CutSupport,
and every valid compact separator. No independently chosen collectors are
intersected. Depth is used only through accepted proof dependencies; no rank or depth
variables or CNF blocks are introduced.
This source is UNCOMPILED. It proves a conditional semantic witness extension,
not existence of an original invariant, a total-Nat language equivalence,
a numeric variable allocation, or full native-CNF equivalence. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
open AnchoredSuccessorOrder TwentyOneStateLowerBound
open RcLeastWitness StrengthenedWitness StrengthenedWitness.TransitionImage
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An original Closed/Safe/seed196 DFA has one same-N representative carrying
all current semantic witness rows and the complete compact-clause family.
The language comparison is restricted to valid pair letters. CutSupport is
proved for the selected least Rc, never assumed for arbitrary raw Rc. -/
theorem original_invariant_has_compact_native_witness {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA N, ∃ K : Nat, ∃ hN : 20 ≤ N,
    ∃ seen : Nat → Fin N → Prop,
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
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
        pivot ∈ CutExactness.FiniteClause.Separator.rcCandidates N →
        ¬ Reach reference pivot.1 pivot.2.1 pivot.2.2 →
        CutExactness.FiniteClause.Separator.Compact.Clause
          reference pivot R (Reach R)) := by
  obtain ⟨S, K, hN, seen, hsc, hss, hseedS, hlS, hnS, hseenS, hlangS⟩ :=
    exists_joint_reachable_prefixSeen_normal_form M hc hs hseed
  obtain ⟨z, last, raw, hjoint, himage, hprojection⟩ :=
    concrete_image_witness S hnS hsc hss hseedS
  have hcuts : CutExactness.CutSupport (resetTail S K)
      (Reach (resetTail S K)) :=
    CutExactness.exact_has_cut_support (resetTail S K)
      (Reach (resetTail S K)) (fun _ _ _ => Iff.rfl)
  have hseedLetters : ∀ a ∈ ([7] : List Nat), a < 19 := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    decide
  refine ⟨resetTail S K, K, hN, seen, z, last, raw,
    (closed_reset_tail_iff S hnS).2 hsc,
    (safe_reset_tail_iff S hnS).2 hss,
    (accepts_reset_tail_valid S hnS ⟨[7], some 18⟩ hseedLetters).2 hseedS,
    native_labels_reset_tail S hnS hlS, reachable_normal_reset_tail S hnS,
    (prefixSeen_reset_tail S hnS hN seen).2 hseenS,
    ?_, hjoint, himage, hprojection, hcuts, ?_⟩
  · intro w hw
    exact (accepts_reset_tail_valid S hnS w hw).trans (hlangS w)
  · intro reference pivot hpivot hunreachable
    exact CutExactness.FiniteClause.Separator.Compact.valid_for_native_DFA
      reference pivot hpivot hunreachable (resetTail S K)
      (Reach (resetTail S K)) hcuts

#print axioms original_invariant_has_compact_native_witness
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness
