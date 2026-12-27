import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! The exact quotient conflict found in the globally guarded 63-state trial.
The physical row was already saved computationally; it is not among the
3293 retained explicit physical proof rows. This source checks that one row
once and derives a conditional separation rule for all state counts.
No candidate-only accepted word is asserted reachable from the original seed. -/
namespace Agent104.DFASafety.NativeRefinements.GuardedHornSeparation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def inputWord : Word := ⟨[12, 17], some 18⟩
def successorWord : Word := ⟨[3, 11, 17], none⟩
def badWord : Word := ⟨[4, 6, 0], none⟩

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
    M.run M.start [3, 11, 17] ≠ M.run M.start [4, 6, 0] := by
  have hout : M.accepts successorWord := by
    rw [← physical_row_checked.2]
    exact ready_step_accepted M hc physical_row_checked.1 ha
  have hreject : ¬ M.accepts badWord :=
    ready_bad_rejected M hs bad_word_checked.1 bad_word_checked.2
  intro he
  apply hreject
  change M.final (M.run M.start [4, 6, 0]) none = true
  change M.final (M.run M.start [3, 11, 17]) none = true at hout
  rw [← he]
  exact hout

/-- At least one of the two concrete quotient identifications must be broken. -/
theorem actual196_quotient_split_required {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [12, 17] ≠ M.run M.start [7] ∨
    M.run M.start [3, 11, 17] ≠ M.run M.start [4, 6, 0] := by
  by_cases he : M.run M.start [12, 17] = M.run M.start [7]
  · right
    apply accepted_input_requires_separation M hc hs
    change M.final (M.run M.start [12, 17]) (some 18) = true
    change M.final (M.run M.start [7]) (some 18) = true at hseed
    rw [he]
    exact hseed
  · exact Or.inl he

#print axioms accepted_input_requires_separation
#print axioms actual196_quotient_split_required
end Agent104.DFASafety.NativeRefinements.GuardedHornSeparation0001
