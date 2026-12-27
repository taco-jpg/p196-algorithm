import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! The exact successor-prefix conflict found in the 54-state seed-isolated trial.
The one new physical row is absent from the 3299 retained source-frozen rows.
The old seed step is already in that catalog and is not repeated here.
The second theorem explicitly assumes acceptance of the first successor word;
no candidate-only input is asserted reachable from the original seed. -/
namespace Agent104.DFASafety.NativeRefinements.GuardedFirstSuccessorSeparation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def inputWord : Word := ⟨[12, 18], some 16⟩
def successorWord : Word := ⟨[3, 12, 16], none⟩
def badWord : Word := ⟨[11], none⟩

private theorem physical_row_checked :
    Ready inputWord ∧ stepWord inputWord = successorWord := by
  decide +kernel

private theorem bad_word_checked :
    Ready badWord ∧ FiniteBad badWord := by
  decide +kernel

/-- If this input is accepted, its successor cannot share the Bad word's state. -/
theorem accepted_input_requires_separation {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (ha : M.accepts inputWord) :
    M.run M.start [3, 12, 16] ≠ M.run M.start [11] := by
  have hout : M.accepts successorWord := by
    rw [← physical_row_checked.2]
    exact ready_step_accepted M hc physical_row_checked.1 ha
  have hreject : ¬ M.accepts badWord :=
    ready_bad_rejected M hs bad_word_checked.1 bad_word_checked.2
  intro he
  apply hreject
  change M.final (M.run M.start [11]) none = true
  change M.final (M.run M.start [3, 12, 16]) none = true at hout
  rw [← he]
  exact hout

/-- At least one of the two concrete quotient identifications must be broken. -/
theorem first_successor_quotient_split_required {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hfirst : M.accepts ⟨[15], some 16⟩) :
    M.run M.start [12, 18] ≠ M.run M.start [15] ∨
    M.run M.start [3, 12, 16] ≠ M.run M.start [11] := by
  by_cases he : M.run M.start [12, 18] = M.run M.start [15]
  · right
    apply accepted_input_requires_separation M hc hs
    change M.final (M.run M.start [12, 18]) (some 16) = true
    change M.final (M.run M.start [15]) (some 16) = true at hfirst
    rw [he]
    exact hfirst
  · exact Or.inl he

#print axioms accepted_input_requires_separation
#print axioms first_successor_quotient_split_required
end Agent104.DFASafety.NativeRefinements.GuardedFirstSuccessorSeparation0001
