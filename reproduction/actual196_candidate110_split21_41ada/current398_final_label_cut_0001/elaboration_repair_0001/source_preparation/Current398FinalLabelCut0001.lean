import P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001

/-!
# A final-label cut for the six saved current398 collision boundaries

The existing six forward-segment and splice-layout certificates are imported
unchanged. The final negative word is rejected by the existing LengthFive398
certificate. No physical row, table, chain checker, or finite calculation is
copied or evaluated in this module.

The first endpoint strengthens the existing run-state disjunction: some
accepted side is accepted and its paired incoming side is rejected. It keeps
the same supplied root-word acceptance, Closed, and Safe premises.

The second endpoint applies that cut to the existing typed length-five
transition graph with an arbitrary new terminal labeling. Its labels take
the optional center directly, so none and some 0 are never identified.
It does not assert that a labeling satisfying closure and safety exists.

The numeric398-to-typed correspondence and compatible original-seed supplier
remain separate prerequisites for their respective concrete applications.
This source is an inert, uncompiled proposal.
-/
namespace Agent104.DFASafety.NativeRefinements.Current398FinalLabelCut0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeRefinements.Current398SixCollisionObstruction0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Some exact alias boundary changes acceptance from true to false. -/
theorem root_word_requires_acceptance_cut {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :
    ∃ i : Fin 6, M.accepts (acceptedWord i) ∧
      ¬ M.accepts (incomingWord i) := by
  letI (w : Word) : Decidable (M.accepts w) :=
    inferInstanceAs (Decidable
      (M.final (M.run M.start w.pairs) w.center = true))
  let propagate : ∀ i : Fin 6, M.accepts (segmentStart i) →
      M.accepts (acceptedWord i) :=
    fun i ha =>
      forwardChain_accepted M hc (segmentStart i) (segmentTail i)
        (forward_segments_checked i) ha (acceptedWord i)
        (splice_layout_checked.2 i)
  have hnegative : ¬ M.accepts (incomingWord 5) :=
    LengthFive398Refinement0001.negative_rejected M hc hs
  have ha0 : M.accepts (acceptedWord 0) := propagate 0 hroot
  exact
    if hb0 : M.accepts (incomingWord 0) then
      let ha1 : M.accepts (acceptedWord 1) := propagate 1 hb0
      if hb1 : M.accepts (incomingWord 1) then
        let ha2 : M.accepts (acceptedWord 2) := propagate 2 hb1
        if hb2 : M.accepts (incomingWord 2) then
          let ha3 : M.accepts (acceptedWord 3) := propagate 3 hb2
          if hb3 : M.accepts (incomingWord 3) then
            let ha4 : M.accepts (acceptedWord 4) := propagate 4 hb3
            if hb4 : M.accepts (incomingWord 4) then
              let ha5 : M.accepts (acceptedWord 5) := propagate 5 hb4
              ⟨5, ha5, hnegative⟩
            else ⟨4, ha4, hb4⟩
          else ⟨3, ha3, hb3⟩
        else ⟨2, ha2, hb2⟩
      else ⟨1, ha1, hb1⟩
    else ⟨0, ha0, hb0⟩

/-- Keep the length-five transition graph and supply fresh terminal labels.
The old copied final predicate is replaced by the given labels. -/
def withLengthFiveFinals {N : Nat} (base : DFA N)
    (labels : Fin (N * 5) → Option Nat → Bool) : DFA (N * 5) where
  positive := (LengthFive398Refinement0001.withExtraLengthFive base).positive
  step := (LengthFive398Refinement0001.withExtraLengthFive base).step
  final := labels

/-- Any closed safe root-accepting labeling on that typed graph must realize
one of the six exact true/false terminal-label cuts. The run states below are
those of the existing length-five graph, independent of the supplied labels. -/
theorem length_five_final_labels_require_cut {N : Nat} (base : DFA N)
    (labels : Fin (N * 5) → Option Nat → Bool)
    (hc : Closed (withLengthFiveFinals base labels))
    (hs : Safe (withLengthFiveFinals base labels))
    (hroot : (withLengthFiveFinals base labels).accepts rootWord) :
    ∃ i : Fin 6,
      labels
        ((LengthFive398Refinement0001.withExtraLengthFive base).run
          (LengthFive398Refinement0001.withExtraLengthFive base).start
          (acceptedWord i).pairs)
        (acceptedWord i).center = true ∧
      labels
        ((LengthFive398Refinement0001.withExtraLengthFive base).run
          (LengthFive398Refinement0001.withExtraLengthFive base).start
          (incomingWord i).pairs)
        (incomingWord i).center = false := by
  have false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
    cases b with
    | false => rfl
    | true => exact False.elim (h rfl)
  obtain ⟨i, ha, hb⟩ :=
    root_word_requires_acceptance_cut (withLengthFiveFinals base labels)
      hc hs hroot
  refine ⟨i, ha, ?_⟩
  apply false_of_not_true
  exact hb

#print axioms root_word_requires_acceptance_cut
#print axioms length_five_final_labels_require_cut
end Agent104.DFASafety.NativeRefinements.Current398FinalLabelCut0001
