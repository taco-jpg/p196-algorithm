import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-!
The saved three-alias obstruction under the original full-word Closed and Safe
properties and acceptance of the actual196 coefficient seed. The finite word
transitions are the same thirteen canonical transitions used by the checker
proof. Existing Core lemmas transfer acceptance and reject the final bad word.
This is a necessary condition for an invariant, not a resolution of P196.
-/
namespace Agent104.DFASafety.Original196ClosedSafeThreeAliasNecessaryCondition0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The exact three state collisions from the saved continuation witness. -/
def ThreeAliases {N : Nat} (M : DFA N) : Prop :=
  M.run M.start [5, 10, 7, 4] = M.run M.start [7, 1, 13] ∧
  M.run M.start [14, 3, 7] = M.run M.start [5, 17, 5] ∧
  M.run M.start [11, 14, 11] = M.run M.start [11, 11, 0, 11]

/-- The first eleven outputs in the saved actual196 canonical path. -/
private def firstElevenWords : List Word := [
  ⟨[15], some 16⟩,
  ⟨[6, 13], none⟩,
  ⟨[13, 7], none⟩,
  ⟨[4, 11], some 14⟩,
  ⟨[9, 3], some 10⟩,
  ⟨[18, 7], some 0⟩,
  ⟨[9, 16, 7], none⟩,
  ⟨[10, 6, 14], some 14⟩,
  ⟨[1, 7, 11, 10], none⟩,
  ⟨[2, 15, 3, 2], none⟩,
  ⟨[5, 10, 7, 4], none⟩]

/-- This closed check uses the unchanged original full-word update. -/
private theorem firstEleven_checked :
    checkForwardChain ⟨[7], some 18⟩ firstElevenWords = true := by
  decide

private theorem forced_word {N : Nat} (M : DFA N) (closed : Closed M)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[5, 10, 7, 4], none⟩ := by
  exact forwardChain_accepted M closed ⟨[7], some 18⟩ firstElevenWords
    firstEleven_checked seed ⟨[5, 10, 7, 4], none⟩ (by decide)

/-- The saved root0 path with edge ordinals 12, 39, 63 and terminal 129. -/
private theorem first_alias_output {N : Nat} (M : DFA N) (closed : Closed M)
    (accepted : M.accepts ⟨[7, 1, 13], none⟩) :
    M.accepts ⟨[14, 3, 7], none⟩ := by
  exact forwardChain_accepted M closed
    ⟨[7, 1, 13], none⟩ [⟨[14, 3, 7], none⟩]
    (by decide) accepted ⟨[14, 3, 7], none⟩ (by decide)

/-- The saved root0 path with edge ordinals 9, 70, 445 and terminal 9. -/
private theorem second_alias_output {N : Nat} (M : DFA N) (closed : Closed M)
    (accepted : M.accepts ⟨[5, 17, 5], none⟩) :
    M.accepts ⟨[11, 14, 11], none⟩ := by
  exact forwardChain_accepted M closed
    ⟨[5, 17, 5], none⟩ [⟨[11, 14, 11], none⟩]
    (by decide) accepted ⟨[11, 14, 11], none⟩ (by decide)

/-- The original Safe premise rejects the same saved exceptional bad word. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (safe : Safe M) : ¬ M.accepts ⟨[11, 11, 0, 11], none⟩ := by
  exact ready_bad_rejected M safe (w := ⟨[11, 11, 0, 11], none⟩)
    (by decide) (by decide)

/-- Every original Closed and Safe DFA accepting the actual196 seed must
distinguish at least one of the same three word pairs, at arbitrary state count. -/
theorem necessary_distinction {N : Nat} (M : DFA N)
    (closed : Closed M) (safe : Safe M)
    (seed : M.accepts ⟨[7], some 18⟩) :
    ¬ ThreeAliases M := by
  intro aliases
  have forced := forced_word M closed seed
  have first_alias : M.accepts ⟨[7, 1, 13], none⟩ := by
    change M.final (M.run M.start [5, 10, 7, 4]) none = true at forced
    change M.final (M.run M.start [7, 1, 13]) none = true
    rw [aliases.1] at forced
    exact forced
  have first_output := first_alias_output M closed first_alias
  have second_alias : M.accepts ⟨[5, 17, 5], none⟩ := by
    change M.final (M.run M.start [14, 3, 7]) none = true at first_output
    change M.final (M.run M.start [5, 17, 5]) none = true
    rw [aliases.2.1] at first_output
    exact first_output
  have second_output := second_alias_output M closed second_alias
  have bad_accept : M.accepts ⟨[11, 11, 0, 11], none⟩ := by
    change M.final (M.run M.start [11, 14, 11]) none = true at second_output
    change M.final (M.run M.start [11, 11, 0, 11]) none = true
    rw [aliases.2.2] at second_output
    exact second_output
  exact safety_rejects_saved_word M safe bad_accept

#print axioms necessary_distinction
end Agent104.DFASafety.Original196ClosedSafeThreeAliasNecessaryCondition0001
