import P196.OriginalForwardImage.PostNeutralRelativeCompletions

namespace P196.OriginalForwardImage.PostNeutralRelativeCompletionsAudit

open Agent107.FoldedTransducer
open P196.OriginalForwardImage.PostNeutralRelativeCompletions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

example : Type := Rows
example : Word → Word → Word → Word → Word → Rows := Rows.mk
example : Rows → Word := Rows.u
example : Rows → Word := Rows.g
example : Rows → Word := Rows.f
example : Rows → Word := Rows.e
example : Rows → Word := Rows.d
example : List Nat → Nat → List Nat := repeats
example : State → Option Nat → Word → Word → Prop := RelativeStep
example : State → Option Nat → Rows → Prop := Completion
example : Word → Prop := FullD
example : Nat → Rows := phaseA
example : Nat → Rows := phaseB

theorem phaseA_completion (n : Nat) :
    Completion ⟨0, 0, 1, -1, true⟩ (some 7) (phaseA n) ∧
    (phaseA n).u.pairs.length = 6 * n + 5 ∧
    (phaseA n).g.pairs.length = 6 * n + 6 ∧
    (phaseA n).f.pairs.length = 6 * n + 6 ∧
    (phaseA n).e.pairs.length = 6 * n + 6 ∧
    (phaseA n).d.pairs.length = 6 * n + 6 ∧
    FullD (phaseA n).d :=
  P196.OriginalForwardImage.PostNeutralRelativeCompletions.phaseA_completion n

theorem phaseB_completion (n : Nat) :
    Completion ⟨0, 1, 0, -1, true⟩ none (phaseB n) ∧
    (phaseB n).u.pairs.length = 6 * n + 2 ∧
    (phaseB n).g.pairs.length = 6 * n + 2 ∧
    (phaseB n).f.pairs.length = 6 * n + 2 ∧
    (phaseB n).e.pairs.length = 6 * n + 2 ∧
    (phaseB n).d.pairs.length = 6 * n + 2 ∧
    FullD (phaseB n).d :=
  P196.OriginalForwardImage.PostNeutralRelativeCompletions.phaseB_completion n

theorem arbitrarily_long_relative_completions (bound : Nat) :
    ∃ a b : Rows,
      Completion ⟨0, 0, 1, -1, true⟩ (some 7) a ∧
      Completion ⟨0, 1, 0, -1, true⟩ none b ∧
      bound < a.u.pairs.length ∧ bound < b.u.pairs.length ∧
      FullD a.d ∧ FullD b.d :=
  P196.OriginalForwardImage.PostNeutralRelativeCompletions.arbitrarily_long_relative_completions bound

#print axioms P196.OriginalForwardImage.PostNeutralRelativeCompletionsAudit.phaseA_completion
#print axioms P196.OriginalForwardImage.PostNeutralRelativeCompletionsAudit.phaseB_completion
#print axioms P196.OriginalForwardImage.PostNeutralRelativeCompletionsAudit.arbitrarily_long_relative_completions

end P196.OriginalForwardImage.PostNeutralRelativeCompletionsAudit
