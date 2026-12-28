import P196.FoldedDFAMonitor.TransitionActions.Core
import P196.FoldedDFAMonitor.AdjacentSwaps.Core
import P196.FoldedDFAMonitor.TerminalSaturation.Boolean

/-!
A concrete obstruction for the actions of [6, 6, 17] and [17, 6, 6].
The forced input is the original time-42 folded word. Replacing its
[6, 6, 17] block leaves a word with 27 actual forward steps to a forbidden
predecessor. The next addition is a palindrome; that palindrome is not
used as the forbidden input.

The literal checker premise retains its original all-width safety and
closure meaning. This module does not construct a passing certificate
or impose a bound on the number of states.
-/
namespace Fusion196.TransitionActions.SixSeventeen
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LocalCounts Fusion196.TerminalSaturation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def witnesses : List Certificate := [
  ⟨[6, 6, 17], [17, 6, 6], ⟨[17, 6, 10, 9, 13, 18, 6, 6, 17, 13], none⟩, [
      .exchange [17, 6, 10, 9, 13, 18] ⟨[13], none⟩ false,
      .forward ⟨[8, 14, 7, 1, 4, 13, 17, 14, 12, 10], some 8⟩,
      .forward ⟨[17, 8, 15, 2, 9, 7, 16, 10, 6, 1], some 18⟩,
      .forward ⟨[8, 16, 14, 8, 11, 16, 14, 8, 7, 7, 10], none⟩,
      .forward ⟨[17, 13, 9, 18, 3, 14, 9, 17, 14, 15, 1], none⟩,
      .forward ⟨[8, 12, 4, 9, 12, 8, 5, 8, 13, 11, 7], some 2⟩,
      .forward ⟨[17, 4, 10, 9, 4, 17, 10, 17, 7, 3, 15], some 4⟩,
      .forward ⟨[8, 12, 5, 0, 14, 12, 9, 9, 15, 10, 9, 10], none⟩,
      .forward ⟨[17, 4, 11, 1, 9, 6, 0, 0, 12, 2, 0, 2], none⟩,
      .forward ⟨[8, 12, 6, 3, 10, 15, 6, 0, 3, 5, 2, 2], some 4⟩,
      .forward ⟨[17, 4, 13, 7, 1, 11, 13, 0, 6, 10, 4, 4], some 8⟩,
      .forward ⟨[8, 12, 8, 11, 8, 3, 6, 4, 6, 7, 5, 8, 12], none⟩,
      .forward ⟨[17, 4, 18, 2, 17, 6, 12, 8, 12, 14, 10, 17, 5], none⟩,
      .forward ⟨[8, 12, 13, 11, 10, 14, 9, 11, 11, 8, 6, 9, 13], some 10⟩,
      .forward ⟨[17, 5, 8, 4, 2, 10, 0, 4, 3, 17, 13, 9, 7], some 2⟩,
      .forward ⟨[8, 13, 13, 12, 6, 3, 1, 4, 7, 11, 12, 3, 17, 9], none⟩,
      .forward ⟨[17, 7, 8, 5, 13, 6, 2, 8, 15, 3, 5, 8, 15, 0], none⟩,
      .forward ⟨[8, 15, 15, 13, 9, 10, 8, 10, 14, 9, 8, 13, 14, 6], some 0⟩,
      .forward ⟨[17, 11, 12, 8, 0, 1, 18, 1, 9, 9, 18, 7, 9, 13], some 0⟩,
      .forward ⟨[8, 10, 5, 11, 8, 1, 10, 10, 11, 9, 8, 16, 17, 3, 4], none⟩,
      .forward ⟨[17, 0, 12, 2, 17, 3, 1, 2, 3, 9, 18, 13, 15, 7, 8], none⟩,
      .forward ⟨[8, 8, 3, 5, 10, 11, 4, 3, 5, 13, 8, 13, 10, 13, 15], some 16⟩,
      .forward ⟨[16, 16, 6, 11, 1, 3, 9, 6, 11, 6, 18, 7, 2, 8, 12], some 14⟩,
      .forward ⟨[7, 14, 13, 8, 3, 4, 12, 15, 8, 8, 15, 16, 9, 10, 11, 8], none⟩,
      .forward ⟨[15, 9, 7, 17, 6, 9, 5, 11, 17, 17, 11, 14, 0, 2, 3, 17], none⟩,
      .forward ⟨[6, 5, 17, 15, 14, 15, 14, 7, 10, 16, 10, 7, 5, 2, 5, 11], some 16⟩,
      .forward ⟨[12, 11, 15, 12, 10, 12, 9, 16, 1, 14, 1, 15, 10, 4, 11, 3], some 14⟩,
      .forward ⟨[3, 5, 8, 9, 4, 4, 3, 7, 8, 6, 6, 7, 7, 5, 6, 5, 8], none⟩
  ]⟩
]

private theorem verified : witnesses.all Certificate.valid = true := by
  decide +kernel

/-- The square of the 6-action cannot commute with the 17-action in a
machine passing the original Boolean checker. -/
theorem block_action_ne {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    ¬ SameAction B.toDFA [6, 6, 17] [17, 6, 6] := by
  exact row_sound B.toDFA (of_boolean B raw rb pass) witnesses verified
    ([6, 6, 17], [17, 6, 6]) (by decide +kernel)

/-- In particular, the 6 and 17 transitions cannot commute everywhere. -/
theorem pair_noncommuting {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    ¬ Fusion196.AdjacentSwaps.Commutes B.toDFA 6 17 := by
  intro commute
  apply block_action_ne B raw rb pass
  intro q
  change B.toDFA.step (B.toDFA.step (B.toDFA.step q 6) 6) 17 =
    B.toDFA.step (B.toDFA.step (B.toDFA.step q 17) 6) 6
  rw [commute (B.toDFA.step q 6), commute q]

/-- A fixed transition table with this block equality has no completion
by final bits and certificate rows for the original Boolean checker. -/
theorem no_fixed_completion {N : Nat} (M : DFA N)
    (sameAction : SameAction M [6, 6, 17] [17, 6, 6]) :
    ¬ (∃ B : BooleanDFA N, SameSteps B.toDFA M ∧
      ∃ raw : Fin N → MonitorState → Bool, ∃ rb : State → Fin N → Fin N → Bool,
        checkBooleanCertificate196 B raw rb = true) := by
  rintro ⟨B, same, raw, rb, pass⟩
  apply block_action_ne B raw rb pass
  intro q
  calc
    B.toDFA.run q [6, 6, 17] = M.run q [6, 6, 17] :=
      sameSteps_run B.toDFA M same q [6, 6, 17] (by decide)
    _ = M.run q [17, 6, 6] := sameAction q
    _ = B.toDFA.run q [17, 6, 6] :=
      (sameSteps_run B.toDFA M same q [17, 6, 6] (by decide)).symm

/-- The same family fails the exact all-width terminal-closure criterion. -/
theorem not_safe_terminal_closure {N : Nat} (M : DFA N)
    (sameAction : SameAction M [6, 6, 17] [17, 6, 6]) :
    ¬ (∀ u, Forced M u → ¬ Forbidden M u) := by
  intro safe
  exact no_fixed_completion M sameAction
    ((fixed_transitions_certificate_iff M).mpr safe)

#print axioms block_action_ne
#print axioms pair_noncommuting
#print axioms no_fixed_completion
#print axioms not_safe_terminal_closure
end Fusion196.TransitionActions.SixSeventeen
