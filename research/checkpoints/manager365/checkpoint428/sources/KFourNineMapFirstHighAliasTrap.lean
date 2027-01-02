import P196.Direct196Nongrowth.KFourNineMapResidualTrap
import P196.Direct196Nongrowth.KFourNineMapInitialModeRestriction
import P196.Direct196Nongrowth.KFourNineMapTerminalBirth

/-!
The saved root6 ->85 ->620 prefix has E coefficients4,9 and A still unset.
Its first-high successor need not have the earlier seven-field U/P/H trap.
The original coefficient9 aliases instead force a different blocking control.
All results are SOURCE_ONLY_UNCOMPILED. No search or transition generator is
executed by this source; no completed physical/orbit model is asserted.
-/
namespace Direct196Nongrowth.KFourNineMapFirstHighAliasTrap

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapResidualTrap
open Direct196Nongrowth.KFourNineMapInitialModeRestriction
open Direct196Nongrowth.KFourNineMapTerminalBirth

set_option autoImplicit false
set_option Elab.async false

structure NineAliasCarryTrap (s : NineControl) : Prop where
  p_delay_lower : 4 ≤ s.p.delay.toNat
  h_low : s.h.low = 1
  h_high : s.h.high = 0
  g_low : s.g.low = 0
  g_high : s.g.high = 0
  g_delay : s.g.delay = 9
  e_low : s.e.low = 1
  a_low : s.a.low = 0
  b_high : s.b.high = 0

private theorem alias_tail_impossible
    (s next : NineControl) (x : NineLabels)
    (bounded : NineBounds s) (trap : NineAliasCarryTrap s)
    (hLower : 4 ≤ x.h)
    (cellH : OriginalCell s.h x.h next.h x.g)
    (cellG : OriginalCell s.g x.g next.g x.e)
    (cellE : OriginalCell s.e x.e next.e x.a)
    (cellA : OriginalCell s.a x.a next.a x.b)
    (cellB : OriginalCell s.b x.b next.b x.d) : False := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, bh, bg, be, ba, _bb⟩
  have hReflected := cellH.1.2.2.2.1
  have hBit := cellH.1.2.2.1
  have hBound := cellH.1.1
  rw [trap.h_high] at hReflected
  have gReflected := cellG.1.2.2.2.1
  have gBit := cellG.1.2.2.1
  rw [trap.g_high] at gReflected
  have hOutput :
      (x.h + s.h.low) % 10 + (x.h + next.h.high) % 10 = x.g := by
    simpa [emit, bh.1] using cellH.2
  rw [trap.h_low] at hOutput
  have gNine : x.g = 9 := by omega
  have gOutput : (x.g + s.g.low) % 10 + s.g.delay.toNat = x.e := by
    simpa [emit, bg.1] using cellG.2
  rw [gNine, trap.g_low, trap.g_delay] at gOutput
  have eEighteen : x.e = 18 := by omega
  have eBit := cellE.1.2.2.1
  have eOutput :
      (x.e + s.e.low) % 10 + (x.e + next.e.high) % 10 = x.a := by
    simpa [emit, be.1] using cellE.2
  rw [eEighteen, trap.e_low] at eOutput
  have aLower : 17 ≤ x.a := by omega
  have aBound := cellA.1.1
  have aBit := cellA.1.2.2.1
  have aOutput :
      (x.a + s.a.low) % 10 + (x.a + next.a.high) % 10 = x.b := by
    simpa [emit, ba.1] using cellA.2
  rw [trap.a_low] at aOutput
  have bLower : 14 ≤ x.b := by omega
  have bReflected := cellB.1.2.2.2.1
  rw [trap.b_high] at bReflected
  omega

theorem nine_alias_trap_blocks_cell
    (s next : NineControl) (x : NineLabels)
    (bounded : NineBounds s) (trap : NineAliasCarryTrap s)
    (cell : NineCell s x next) : False := by
  have bp : s.p.overflow = 1 := bounded.2.2.2.1.1
  have output : (x.p + s.p.low) % 10 + s.p.delay.toNat = x.h := by
    simpa [emit, bp] using cell.p.2
  have hLower : 4 ≤ x.h := by have := trap.p_delay_lower; omega
  exact alias_tail_impossible s next x bounded trap hLower
    cell.h cell.g cell.e cell.a cell.b

theorem nine_alias_trap_blocks_even
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (bounded : NineBounds s) (trap : NineAliasCarryTrap s)
    (block : EvenCenterBlock s next x center before after) : False := by
  have bp : s.p.overflow = 1 := bounded.2.2.2.1.1
  have extra : (x.p + s.p.low) % 10 + s.p.delay.toNat = x.h := by
    simpa [terminalExtra, bp] using block.p_end.2.1
  have hLower : 4 ≤ x.h := by have := trap.p_delay_lower; omega
  exact alias_tail_impossible s next x bounded trap hLower
    block.pair_h block.pair_g block.pair_e block.pair_a block.pair_b

theorem nine_alias_trap_blocks_odd
    (s next final : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds s) (trap : NineAliasCarryTrap s)
    (block : OddCenterBlock s next final x hCenter gCenter last before after) :
    False := by
  have bp : s.p.overflow = 1 := bounded.2.2.2.1.1
  have output : (x.p + s.p.low) % 10 + s.p.delay.toNat = x.h := by
    simpa [emit, bp] using block.pair_p.2
  have hLower : 4 ≤ x.h := by have := trap.p_delay_lower; omega
  exact alias_tail_impossible s next x bounded trap hLower
    block.pair_h block.pair_g block.pair_e block.pair_a block.pair_b

theorem nine_alias_trap_blocks_residual_terminal
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (bounded : NineBounds (states n))
    (trap : NineAliasCarryTrap (states n))
    (terminal : ResidualTerminal parity n states labels flags) : False := by
  cases parity with
  | even =>
    obtain ⟨center, block⟩ := terminal
    exact nine_alias_trap_blocks_even _ _ _ _ _ _ bounded trap block
  | odd =>
    obtain ⟨hCenter, gCenter, last, block⟩ := terminal
    exact nine_alias_trap_blocks_odd _ _ _ _ _ _ _ _ _ bounded trap block

theorem residual_nine_alias_trap_impossible
    (n i : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (lower : 3 ≤ i) (upper : i ≤ n)
    (trap : NineAliasCarryTrap (states i)) : False := by
  have bounded := trace.bounded i lower (by omega)
  by_cases interior : i < n
  · exact nine_alias_trap_blocks_cell _ _ _ bounded trap
      (trace.steps i lower interior).1
  · have atEnd : i = n := by omega
    subst i
    exact nine_alias_trap_blocks_residual_terminal _ _ _ _ _ bounded trap trace.terminal

/-- The exact root6 cut from the saved single diagnostic; sigma is retained. -/
def savedBits : CutInputs :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Saved node85, not a newly selected actual row. -/
def savedFirst : NineControl :=
  ⟨⟨1, 0, 1, 2, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨1, 1, 0, 6, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨1, 1, 0, 3, true⟩,
    ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩⟩

/-- Saved node620, with both E/A flags still unset. -/
def savedSecond : NineControl :=
  ⟨⟨1, 0, 1, 0, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨1, 0, 0, 5, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨1, 0, 0, 5, true⟩,
    ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩⟩

def savedFirstLabels : NineLabels := ⟨1, 3, 8, 16, 16, 13, 4, 9, 9, 9⟩

def savedSecondLabels : NineLabels := ⟨9, 11, 2, 5, 12, 5, 9, 9, 9, 9⟩

theorem saved_two_cell_prefix :
    CutCompatible savedBits ∧
    savedBits.epsilon.val = 0 ∧ savedBits.eta.val = 1 ∧
    NineBounds (cutControl savedBits) ∧ NineBounds savedFirst ∧ NineBounds savedSecond ∧
    FlaggedNineCell (cutControl savedBits) ⟨false, false, true⟩
      savedFirstLabels savedFirst ⟨false, false, true⟩ ∧
    FlaggedNineCell savedFirst ⟨false, false, true⟩
      savedSecondLabels savedSecond ⟨false, false, true⟩ := by
  refine ⟨by decide, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨?_, by decide⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide
  · refine ⟨?_, by decide⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide

structure ForcedAliasHighAt (next : NineControl) (x : NineLabels) : Prop where
  labels : x.w = 15 ∧ x.v = 5 ∧ x.u = 12 ∧ x.p = 4 ∧ x.h = 9 ∧
    x.g = 9 ∧ x.e = 14 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 9
  w_free : next.w.high ≤ 1 ∧ next.w.low = 1 ∧
    next.w.delay = Int.ofNat (5 + next.w.high)
  p_free : next.p.high ≤ 1 ∧ next.p.low = 0 ∧
    next.p.delay = Int.ofNat (4 + next.p.high)
  u_ports : next.u.low = 1 ∧ next.u.high = 0
  trap : NineAliasCarryTrap next
  outside_seven : ¬ ThreeHighCarryTrap next

theorem saved_second_high_forces_alias
    (next : NineControl) (x : NineLabels)
    (cell : NineCell savedSecond x next) (high : 10 ≤ x.e) :
    NineCell savedSecond x next ∧ ForcedAliasHighAt next x := by
  have wb := cell.w.1.1
  have vb := cell.v.1.1
  have ub := cell.u.1.1
  have pb := cell.p.1.1
  have hb := cell.h.1.1
  have gb := cell.g.1.1
  have eb := cell.e.1.1
  have ab := cell.a.1.1
  have bb := cell.b.1.1
  have wBit := cell.w.1.2.2.1
  have vBit := cell.v.1.2.2.1
  have uBit := cell.u.1.2.2.1
  have pBit := cell.p.1.2.2.1
  have hBit := cell.h.1.2.2.1
  have gBit := cell.g.1.2.2.1
  have eBit := cell.e.1.2.2.1
  have aBit := cell.a.1.2.2.1
  have bBit := cell.b.1.2.2.1
  have wr : (x.w + next.w.high) / 10 = 1 := cell.w.1.2.2.2.1
  have vr : (x.v + next.v.high) / 10 = 0 := cell.v.1.2.2.2.1
  have ur : (x.u + next.u.high) / 10 = 1 := cell.u.1.2.2.2.1
  have pr : (x.p + next.p.high) / 10 = 0 := cell.p.1.2.2.2.1
  have hr : (x.h + next.h.high) / 10 = 0 := cell.h.1.2.2.2.1
  have gr : (x.g + next.g.high) / 10 = 0 := cell.g.1.2.2.2.1
  have er : (x.e + next.e.high) / 10 = 1 := cell.e.1.2.2.2.1
  have ar : (x.a + next.a.high) / 10 = 1 := cell.a.1.2.2.2.1
  have br : (x.b + next.b.high) / 10 = 0 := cell.b.1.2.2.2.1
  have wo : x.w % 10 = x.v := by simpa [savedSecond, emit] using cell.w.2
  have vo : (x.v + 1) % 10 + (x.v + next.v.high) % 10 = x.u := by
    simpa [savedSecond, emit] using cell.v.2
  have uo : x.u % 10 + (x.u + next.u.high) % 10 = x.p := by
    simpa [savedSecond, emit] using cell.u.2
  have po : x.p % 10 + 5 = x.h := by simpa [savedSecond, emit] using cell.p.2
  have ho : (x.h + 1) % 10 + (x.h + next.h.high) % 10 = x.g := by
    simpa [savedSecond, emit] using cell.h.2
  have go : x.g % 10 + 5 = x.e := by simpa [savedSecond, emit] using cell.g.2
  have eo : x.e % 10 + (x.e + next.e.high) % 10 = x.a := by
    simpa [savedSecond, emit] using cell.e.2
  have ao : x.a % 10 + (x.a + next.a.high) % 10 = x.b := by
    simpa [savedSecond, emit] using cell.a.2
  have bo : (x.b + 1) % 10 + (x.b + next.b.high) % 10 = x.d := by
    simpa [savedSecond, emit] using cell.b.2
  have hNine : x.h = 9 := by omega
  have gNine : x.g = 9 := by omega
  have eFourteen : x.e = 14 := by omega
  have aNine : x.a = 9 := by omega
  have bNine : x.b = 9 := by omega
  have pFour : x.p = 4 := by omega
  have uTwelve : x.u = 12 := by omega
  have vFive : x.v = 5 := by omega
  have wFifteen : x.w = 15 := by omega
  have wl := congrArg State.low cell.w.1.2.2.2.2
  have ul := congrArg State.low cell.u.1.2.2.2.2
  have pl := congrArg State.low cell.p.1.2.2.2.2
  have hl := congrArg State.low cell.h.1.2.2.2.2
  have gl := congrArg State.low cell.g.1.2.2.2.2
  have el := congrArg State.low cell.e.1.2.2.2.2
  have al := congrArg State.low cell.a.1.2.2.2.2
  change next.w.low = x.w / 10 at wl
  change next.u.low = x.u / 10 at ul
  change next.p.low = x.p / 10 at pl
  change next.h.low = (x.h + 1) / 10 at hl
  change next.g.low = x.g / 10 at gl
  change next.e.low = x.e / 10 at el
  change next.a.low = x.a / 10 at al
  have wd : next.w.delay = Int.ofNat ((x.w + next.w.high) % 10) := by
    simpa [savedSecond, nextState] using congrArg State.delay cell.w.1.2.2.2.2
  have pd : next.p.delay = Int.ofNat ((x.p + next.p.high) % 10) := by
    simpa [savedSecond, nextState] using congrArg State.delay cell.p.1.2.2.2.2
  have gd : next.g.delay = Int.ofNat ((x.g + next.g.high) % 10) := by
    simpa [savedSecond, nextState] using congrArg State.delay cell.g.1.2.2.2.2
  have uOne : next.u.low = 1 := by omega
  refine ⟨cell, {
    labels := ⟨wFifteen, vFive, uTwelve, pFour, hNine, gNine, eFourteen,
      aNine, bNine, by omega⟩
    w_free := ⟨wBit, by omega, by omega⟩
    p_free := ⟨pBit, by omega, by omega⟩
    u_ports := ⟨uOne, by omega⟩
    trap := {
      p_delay_lower := by omega
      h_low := by omega
      h_high := by omega
      g_low := by omega
      g_high := by omega
      g_delay := by omega
      e_low := by omega
      a_low := by omega
      b_high := by omega
    }
    outside_seven := ?_
  }⟩
  intro wrong
  have := wrong.u_low
  omega

def savedHighLabels : NineLabels := ⟨15, 5, 12, 4, 9, 9, 14, 9, 9, 9⟩

/-- One exact prefix successor uses W/P reflected0.
The preceding universal theorem retains both original free reflected bits. -/
def savedHighNext : NineControl :=
  ⟨⟨1, 1, 0, 5, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩,
    ⟨1, 0, 0, 4, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨1, 0, 0, 9, true⟩,
    ⟨0, 1, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩⟩

theorem saved_prefix_first_high_outside_seven :
    NineBounds savedHighNext ∧
    FlaggedNineCell savedSecond ⟨false, false, true⟩
      savedHighLabels savedHighNext ⟨true, false, true⟩ ∧
    10 ≤ savedHighLabels.e ∧
    NineAliasCarryTrap savedHighNext ∧ ¬ ThreeHighCarryTrap savedHighNext := by
  have cell : NineCell savedSecond savedHighLabels savedHighNext := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide
  have forced := (saved_second_high_forces_alias _ _ cell (by decide)).2
  exact ⟨by decide, ⟨cell, by decide⟩, by decide, forced.trap, forced.outside_seven⟩

theorem residual_saved_second_high_impossible
    (n i : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (lower : 3 ≤ i) (interior : i < n)
    (same : states i = savedSecond) (high : 10 ≤ (labels i).e) : False := by
  have cell := (trace.steps i lower interior).1
  rw [same] at cell
  have forced := (saved_second_high_forces_alias _ _ cell high).2
  exact residual_nine_alias_trap_impossible n (i + 1) parity states labels flags
    trace (by omega) (by omega) forced.trap

end Direct196Nongrowth.KFourNineMapFirstHighAliasTrap
