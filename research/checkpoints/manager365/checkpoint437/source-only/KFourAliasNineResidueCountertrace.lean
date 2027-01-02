import P196.Direct196Nongrowth.KFourAliasNineResidueFreedom

/-!
The exact14cb cut3->completedControl prefix is reused by theorem application.
Five specified original cells attach it to the c294 suffix, giving one
complete ResidualTrace12.odd and the SAME CompletedAliasNineAt record.
This refutes only the unrestricted finite-projection residue goals.
The represented W width25 and E width28 fail the actual late-width47
condition; no actual196/canonical/minimality/history converse is supplied.
SOURCE_ONLY_UNCOMPILED. No parent proof/checker replay, search, transition
generation, compiler, or native execution.
-/
namespace Direct196Nongrowth.KFourAliasNineResidueCountertrace

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourCompletedControlResidue
open Direct196Nongrowth.KFourCompletedGammaZeroTransfer
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourAliasNineExitRelation
open Direct196Nongrowth.KFourAliasNineResidueFreedom

set_option autoImplicit false
set_option Elab.async false

def counterStates (i : Nat) : NineControl :=
  if i ≤ 4 then completedStates i
  else if i = 5 then completedControl
  else if i = 6 then NineState 0 1 0
  else if i = 7 then NineReturnState 1 0 0 0 0
  else if i = 8 then FourteenState 1 0 0 0 0 0
  else if i = 9 then FourteenAliasState 1 1 0
  else if i = 10 then freedomStart
  else if i = 11 then freedomMiddle
  else if i = 12 then freedomTerminal
  else freedomEnd

def counterLabels (i : Nat) : NineLabels :=
  if i ≤ 4 then completedLabels i
  else if i = 5 then ⟨8, 16, 12, 5, 15, 11, 9, 9, 9, 0⟩
  else if i = 6 then ⟨0, 8, 17, 16, 12, 5, 7, 16, 12, 5⟩
  else if i = 7 then ⟨14, 5, 10, 2, 9, 9, 14, 9, 9, 9⟩
  else if i = 8 then ⟨9, 4, 9, 0, 2, 5, 14, 9, 9, 9⟩
  else if i = 9 then ⟨8, 18, 17, 15, 6, 13, 9, 9, 9, 9⟩
  else if i = 10 then ⟨2, 10, 1, 4, 10, 0, 4, 9, 9, 9⟩
  else if i = 11 then ⟨5, 7, 15, 11, 6, 13, 4, 9, 9, 9⟩
  else ⟨2, 7, 14, 10, 3, 6, 10, 1, 3, 7⟩

def counterFlags (i : Nat) : HighFlags := completedFlags i

theorem counter_middle_bounds :
    NineBounds (NineState 0 1 0) ∧
      NineBounds (NineReturnState 1 0 0 0 0) ∧
      NineBounds (FourteenState 1 0 0 0 0 0) ∧
      NineBounds (FourteenAliasState 1 1 0) := by
  simp [NineBounds, FixedStateBounds, NineState, NineReturnState,
    FourteenState, FourteenAliasState]

theorem counter_bridge_cells :
    FlaggedNineCell completedControl allHigh
      ⟨8, 16, 12, 5, 15, 11, 9, 9, 9, 0⟩ (NineState 0 1 0) allHigh ∧
    FlaggedNineCell (NineState 0 1 0) allHigh
      ⟨0, 8, 17, 16, 12, 5, 7, 16, 12, 5⟩ (NineReturnState 1 0 0 0 0) allHigh ∧
    FlaggedNineCell (NineReturnState 1 0 0 0 0) allHigh
      ⟨14, 5, 10, 2, 9, 9, 14, 9, 9, 9⟩ (FourteenState 1 0 0 0 0 0) allHigh ∧
    FlaggedNineCell (FourteenState 1 0 0 0 0 0) allHigh
      ⟨9, 4, 9, 0, 2, 5, 14, 9, 9, 9⟩ (FourteenAliasState 1 1 0) allHigh ∧
    FlaggedNineCell (FourteenAliasState 1 1 0) allHigh
      ⟨8, 18, 17, 15, 6, 13, 9, 9, 9, 9⟩ freedomStart allHigh := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, completedControl, NineState]
  · refine ⟨?_, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, NineState, NineReturnState]
  · refine ⟨?_, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, NineReturnState, FourteenState]
  · exact ⟨(fourteen_alias_local_cell 1 1 0 (by omega) (by omega) (by omega)).2.2, rfl⟩
  · refine ⟨?_, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState,
        FourteenAliasState, freedomStart, AliasNineState]


/-- The existing14cb prefix is reused literally at indices3 and4. -/
theorem counter_complete_trace :
    ResidualTrace 12 .odd counterStates counterLabels counterFlags := by
  refine {
    room := by omega
    start := complete_residual_trace.start
    initial_flags := rfl
    bounded := ?_
    steps := ?_
    terminal := ?_
  }
  · intro i lower upper
    have positions : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact complete_residual_trace.bounded 3 (by omega) (by omega)
    · exact complete_residual_trace.bounded 4 (by omega) (by omega)
    · exact neutral_birth_step.1
    · exact counter_middle_bounds.1
    · exact counter_middle_bounds.2.1
    · exact counter_middle_bounds.2.2.1
    · exact counter_middle_bounds.2.2.2
    · exact freedom_bounds.1
    · exact freedom_bounds.2.1
    · exact freedom_bounds.2.2.1
    · exact freedom_bounds.2.2.2
    · exact freedom_bounds.2.2.2
  · intro i lower upper
    have positions : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact complete_residual_trace.steps 3 (by omega) (by omega)
    · exact complete_residual_trace.steps 4 (by omega) (by omega)
    · exact counter_bridge_cells.1
    · exact counter_bridge_cells.2.1
    · exact counter_bridge_cells.2.2.1
    · exact counter_bridge_cells.2.2.2.1
    · exact counter_bridge_cells.2.2.2.2
    · exact freedom_first_cell
    · exact freedom_second_cell
  · exact ⟨2, 4, ⟨10, 2, 4, 8⟩, freedom_odd_terminal⟩

/-- All guards of the existing CompletedAliasNineAt supplier are supplied
by the SAME concrete trace, using its original public attachment. -/
theorem counter_completed_alias :
    CompletedAliasNineAt 12 .odd counterStates counterLabels counterFlags := by
  have gamma := actual_completed_gamma_zero 12 .odd counterStates counterLabels
    counterFlags counter_complete_trace rfl (by omega) rfl rfl
  exact actual_completed_alias_nine 12 .odd counterStates counterLabels counterFlags
    gamma rfl rfl

theorem counter_completed_exit :
    CompletedAliasExitAt 12 .odd counterStates counterLabels counterFlags := by
  exact actual_completed_alias_exit 12 .odd counterStates counterLabels
    counterFlags counter_completed_alias

/-- The retained suffix has mass56, not a merely compatible residue2 base
after a single E4. There are two consecutive E4 pairs before its terminal. -/
theorem counter_suffix_mass :
    2 * DecimalMass.wordSum (fun offset => (counterLabels (10 + offset)).e) 3 +
        2 * 10 = 56 ∧
      (2 * DecimalMass.wordSum (fun offset => (counterLabels (10 + offset)).e) 3 +
        2 * 10) % 3 = 2 := by
  simp [DecimalMass.wordSum, counterLabels]

theorem counter_refutes_alias_suffix : ¬ AliasNineSuffixResidueNeeded := by
  intro excluded
  have impossible := excluded 12 .odd counterStates counterLabels counterFlags
    counter_completed_alias 2 4 ⟨10, 2, 4, 8⟩ freedom_odd_terminal
  simpa [DecimalMass.wordSum, counterLabels] using impossible

theorem counter_refutes_completed_residue : ¬ CompletedContinuationResidueNeeded := by
  intro excluded
  have impossible := excluded 12 .odd counterStates counterLabels counterFlags
    counter_complete_trace (by omega) rfl 2 4 ⟨10, 2, 4, 8⟩ freedom_odd_terminal
  simpa [DecimalMass.wordSum, counterLabels] using impossible

/-- These are only the widths represented by this odd finite projection.
The original actual196 late-width condition is not supplied and fails here. -/
theorem counter_widths :
    25 = 2 * 12 + 1 ∧ 12 = 25 / 2 ∧
      25 + 1 = 26 ∧ 25 + 2 = 27 ∧ 25 + 3 = 28 ∧
      ¬ 47 ≤ 25 ∧ ¬ 47 ≤ 28 := by
  omega

end Direct196Nongrowth.KFourAliasNineResidueCountertrace
