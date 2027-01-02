import P196.Direct196Nongrowth.KFourNineMapFirstHighAliasTrap

/-!
An exact even completion of the finite ResidualTrace projection.
The first edge is literal saved root6 -> node108 of the one capped diagnostic.
The second edge and terminal block are derived from the original equations;
no transition generator, search, Lean compiler, or native run was executed.

The G/B outgoing reflected bits on the neutral P=9 edge are both1.
This is a counterexample only to ResidualNoAllHigh. No canonical196 row,
original first-hit caller, full pre-cut actual history, or late-width premise
is supplied. The represented widths are J=10, J+1=11, J+2=12, J+3=13.
Every declaration remains SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourNineMapNeutralAliasCompletion

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapResidualTrap
open Direct196Nongrowth.KFourNineMapFirstHighAliasTrap

set_option autoImplicit false
set_option Elab.async false

/-- Literal saved node108. Its parent is the exact root6 cut savedBits. -/
def middleControl : NineControl :=
  ⟨⟨1, 0, 0, 1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨1, 1, 0, 7, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨1, 1, 1, 5, true⟩,
    ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩⟩

def firstLabels : NineLabels := ⟨1, 3, 8, 17, 17, 14, 5, 11, 2, 6⟩

theorem saved_first_step :
    CutCompatible savedBits ∧
    savedBits.epsilon.val = 0 ∧ savedBits.eta.val = 1 ∧
    NineBounds (cutControl savedBits) ∧ NineBounds middleControl ∧
    FlaggedNineCell (cutControl savedBits) ⟨false, false, true⟩
      firstLabels middleControl ⟨false, true, true⟩ := by
  refine ⟨by decide, rfl, rfl, by decide, by decide, ?_⟩
  refine ⟨?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide

/-- The neutral P=9 branch keeps reflected0/delay9 at P.
G and B instead take their actual outgoing reflected1 alternatives. -/
def completedControl : NineControl :=
  ⟨⟨1, 0, 0, 8, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨1, 1, 0, 9, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨1, 1, 1, 7, true⟩,
    ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩⟩

def birthLabels : NineLabels := ⟨8, 9, 9, 9, 7, 16, 12, 4, 10, 1⟩

theorem neutral_birth_step :
    NineBounds completedControl ∧
    FlaggedNineCell middleControl ⟨false, true, true⟩
      birthLabels completedControl ⟨true, true, true⟩ ∧
    birthLabels.p = 9 ∧ completedControl.p.high = 0 ∧
    completedControl.p.delay = 9 ∧
    completedControl.g.high = 1 ∧ completedControl.b.high = 1 ∧
    10 ≤ birthLabels.e := by
  refine ⟨by decide, ?_, rfl, rfl, rfl, rfl, rfl, by decide⟩
  refine ⟨?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide

/-- W/V/U/P are inactive after their even terminal equations. They remain
bounded here; no extra OriginalCell equation is asserted for those fields. -/
def terminalControl : NineControl :=
  ⟨⟨1, 0, 0, 8, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨1, 1, 0, 9, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩⟩

/-- The W label is inactive. V/U/P are genuine true centers, while H..D
are the original remaining paired coefficients. -/
def evenLabels : NineLabels := ⟨0, 16, 12, 4, 14, 9, 7, 15, 10, 1⟩

def evenCenters : LastFour := ⟨0, 0, 2, 6⟩

theorem original_even_terminal :
    NineBounds terminalControl ∧
    EvenCenterBlock completedControl terminalControl evenLabels evenCenters
      ⟨true, true, true⟩ ⟨true, true, true⟩ := by
  refine ⟨by decide, {
    w_end := by decide
    v_end := by decide
    u_end := by decide
    p_end := by decide
    pair_h := by decide
    pair_g := by decide
    pair_e := by decide
    pair_a := by decide
    pair_b := by decide
    h_end := by decide
    g_end := by decide
    e_end := by decide
    a_end := by decide
    b_end := by decide
    d_pair_low := by decide
    d_center_low := by decide
    d_center_even := by decide
    flags := rfl
  }⟩

/-- Only indices3..7 are constrained by this finite projection. -/
def completedStates (i : Nat) : NineControl :=
  if i = 3 then cutControl savedBits
  else if i = 4 then middleControl
  else if i = 5 then completedControl
  else terminalControl

def completedLabels (i : Nat) : NineLabels :=
  if i = 3 then firstLabels else if i = 4 then birthLabels else evenLabels

def completedFlags (i : Nat) : HighFlags :=
  if i ≤ 3 then ⟨false, false, true⟩
  else if i = 4 then ⟨false, true, true⟩
  else ⟨true, true, true⟩

theorem complete_residual_trace :
    ResidualTrace 5 .even completedStates completedLabels completedFlags := by
  refine {
    room := by decide
    start := ⟨savedBits, saved_first_step.1, rfl⟩
    initial_flags := rfl
    bounded := ?_
    steps := ?_
    terminal := ?_
  }
  · intro i lower upper
    have positions : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl
    · exact saved_first_step.2.2.2.1
    · exact saved_first_step.2.2.2.2.1
    · exact neutral_birth_step.1
    · exact original_even_terminal.1
    · exact original_even_terminal.1
  · intro i lower upper
    have positions : i = 3 ∨ i = 4 := by omega
    rcases positions with rfl | rfl
    · exact saved_first_step.2.2.2.2.2
    · exact neutral_birth_step.2.1
  · exact ⟨evenCenters, original_even_terminal.2⟩

/-- The original first-E-high event is at index4. Both already defined trap
predicates fail at its successor, in this complete finite trace. -/
theorem first_high_outside_both_traps :
    (∀ i, 3 ≤ i → i < 4 → (completedLabels i).e ≤ 9) ∧
    (completedFlags 4).e = false ∧ 10 ≤ (completedLabels 4).e ∧
    (completedFlags 5).e = true ∧
    ¬ (ThreeHighCarryTrap (completedStates 5) ∨
      NineAliasCarryTrap (completedStates 5)) := by
  refine ⟨?_, rfl, by decide, rfl, ?_⟩
  · intro i lower upper
    have same : i = 3 := by omega
    subst i
    decide
  · intro trapped
    rcases trapped with oldTrap | aliasTrap
    · have impossible := oldTrap.p_high
      change 0 = 1 at impossible
      omega
    · have impossible := aliasTrap.h_low
      change 0 = 1 at impossible
      omega

theorem finite_projection_not_no_all_high : ¬ ResidualNoAllHigh := by
  intro excluded
  exact excluded 5 .even completedStates completedLabels completedFlags
    complete_residual_trace rfl

/-- These are the represented even widths only. In particular the original
late-width47 condition is absent and is false for this finite completion. -/
theorem completion_widths :
    10 = 2 * 5 ∧ 5 = 10 / 2 ∧
    10 + 1 = 11 ∧ 10 + 2 = 12 ∧ 10 + 3 = 13 ∧
    ¬ 47 ≤ 10 ∧ ¬ 47 ≤ 13 := by
  decide

end Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
