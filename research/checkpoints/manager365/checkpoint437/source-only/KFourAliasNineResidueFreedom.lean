import P196.Direct196Nongrowth.KFourAliasFourTerminalPorts

/-!
An analytically derived original-cell suffix from one exact AliasNineState.
Two E4 interior pairs are followed by a genuine odd terminal with E-pair10
and E-extra10. Total remaining E contribution is56, of residue2.
This is a local full-control obstruction to a residue1 potential. A complete
ResidualTrace or CompletedAliasNineAt prefix is NOT supplied in this file.
No actual196/canonical/minimality/clock assertion is made.
SOURCE_ONLY_UNCOMPILED. No search, transition generation, native/compiler
execution, or parent replay.
-/
namespace Direct196Nongrowth.KFourAliasNineResidueFreedom

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourAliasFourTerminalPorts

set_option autoImplicit false
set_option Elab.async false

def freedomStart : NineControl := AliasNineState 1 1 0 0 0 0

def freedomMiddle : NineControl :=
  FourZeroState ⟨1, 0, 0, 2, true⟩
    ⟨0, 1, 0, -1, true⟩ ⟨0, 0, 1, -1, true⟩ 0 1 1 0

def freedomTerminal : NineControl :=
  ⟨⟨1, 0, 0, 5, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 1, -1, true⟩,
    ⟨1, 1, 1, 2, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨1, 1, 0, 3, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩⟩

/-- All inactive coordinates are retained; the E/A/B extras leave their states fixed. -/
def freedomEnd : NineControl :=
  ⟨freedomTerminal.w,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 1, -1, true⟩,
    ⟨1, 1, 1, 1, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨1, 0, 0, 6, true⟩, ⟨0, 1, 1, -1, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩⟩

def allHigh : HighFlags := ⟨true, true, true⟩

theorem freedom_bounds :
    NineBounds freedomStart ∧ NineBounds freedomMiddle ∧
      NineBounds freedomTerminal ∧ NineBounds freedomEnd := by
  simp [NineBounds, FixedStateBounds, freedomStart, AliasNineState,
    freedomMiddle, FourZeroState, freedomTerminal, freedomEnd]

theorem freedom_first_cell :
    FlaggedNineCell freedomStart allHigh
      ⟨2, 10, 1, 4, 10, 0, 4, 9, 9, 9⟩ freedomMiddle allHigh := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, freedomStart,
        AliasNineState, freedomMiddle, FourZeroState]
  · rfl

theorem freedom_second_cell :
    FlaggedNineCell freedomMiddle allHigh
      ⟨5, 7, 15, 11, 6, 13, 4, 9, 9, 9⟩ freedomTerminal allHigh := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, freedomMiddle,
        FourZeroState, freedomTerminal]
  · rfl

theorem freedom_odd_terminal :
    OddCenterBlock freedomTerminal freedomEnd freedomEnd
      ⟨2, 7, 14, 10, 3, 6, 10, 1, 3, 7⟩
      2 4 ⟨10, 2, 4, 8⟩ allHigh allHigh := by
  refine {
    w_end := ?_, pair_v := ?_, pair_u := ?_, pair_p := ?_,
    pair_h := ?_, pair_g := ?_, pair_e := ?_, pair_a := ?_, pair_b := ?_,
    v_end := ?_, u_end := ?_, p_end := ?_, h_end := ?_, g_end := ?_,
    extra_e := ?_, extra_a := ?_, extra_b := ?_,
    e_end := ?_, a_end := ?_, b_end := ?_,
    d_pair_low := ?_, d_extra_low := ?_, flags := ?_ }
  all_goals simp [freedomTerminal, freedomEnd, allHigh, tickFlags,
    OriginalCell, Transition, emit, nextState,
    TerminalLink, Terminal, terminalExtra, terminalCenter]

theorem freedom_residue :
    (2 * 4 + 2 * 4 + 2 * 10 + 2 * 10) % 3 = 2 ∧
      (2 * 4 + 2 * 4 + 2 * 10 + 2 * 10) % 3 ≠ 1 := by
  omega

/-- The obstruction includes the complete control and all three high flags.
The two transfer equalities and the genuine terminal base cannot coexist
with an entry value1. This does not assert reachability from the original cut3. -/
theorem freedom_blocks_entry_one_potential
    (rho : NineControl → HighFlags → Nat)
    (entry : rho freedomStart allHigh % 3 = 1)
    (first : rho freedomStart allHigh % 3 =
      (2 * 4 + rho freedomMiddle allHigh) % 3)
    (second : rho freedomMiddle allHigh % 3 =
      (2 * 4 + rho freedomTerminal allHigh) % 3)
    (terminal : rho freedomTerminal allHigh % 3 =
      (2 * 10 + 2 * 10) % 3) : False := by
  omega

end Direct196Nongrowth.KFourAliasNineResidueFreedom
