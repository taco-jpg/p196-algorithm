import P196.Direct196Nongrowth.KFourNineMapNeutralAliasPadding

/-!
Necessary first-cell profiles at the exact completedControl of14cb.
This source retains all original cells and free reflected bits. It does
not yet assert a residue law for arbitrary-length continuations.
SOURCE_ONLY_UNCOMPILED. No new transition generation, search, compiler,
native execution, or earlier-checker replay.
-/
namespace Direct196Nongrowth.KFourCompletedControlResidue

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourNineMapNeutralAliasPadding

set_option autoImplicit false
set_option Elab.async false

private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

structure CompletedSevenAt (x : NineLabels) (next : NineControl) : Prop where
  g : x.g = 9
  e : x.e = 7
  h_reflected : next.h.high = 1
  g_reflected : next.g.high = 1
  downstream :
    x.a = 15 + next.e.high ∧
    x.b = 10 + 2 * next.e.high + next.a.high ∧
    x.d = 1 + 4 * next.e.high + 2 * next.a.high + next.b.high
  upstream :
    (x.w = 1 ∧ x.v = 9 ∧ x.u = 9 ∧ x.p = 9 ∧ x.h = 9 ∧
      next.v.high = 1 ∧ next.u.high = 1 ∧ next.p.high = 0) ∨
    (x.w = 6 ∧ x.v = 14 ∧ x.u = 9 ∧ x.p = 9 ∧ x.h = 9 ∧
      next.v.high = 1 ∧ next.u.high = 1 ∧ next.p.high = 0) ∨
    (x.w = 8 ∧ x.v = 16 ∧ x.u = 12 ∧ x.p = 4 ∧ x.h = 14 ∧
      next.v.high = 0 ∧ next.u.high = 0) ∨
    (x.w = 9 ∧ x.v = 17 ∧ x.u = 14 ∧ x.p = 9 ∧ x.h = 9 ∧
      next.w.high = 0 ∧ next.v.high = 0 ∧ next.u.high = 1 ∧
      next.p.high = 0)

structure CompletedEightAt (x : NineLabels) (next : NineControl) : Prop where
  labels : x.w = 8 ∧ x.v = 16 ∧ x.u = 12 ∧ x.p = 5 ∧ x.h = 15 ∧
    x.g = 10 ∧ x.e = 8 ∧ x.a = 17 ∧ x.b = 14 ∧ x.d = 9
  reflected : next.v.high = 0 ∧ next.u.high = 1 ∧ next.h.high = 0 ∧
    next.e.high = 0 ∧ next.a.high = 0 ∧ next.b.high = 0

structure CompletedNineAt (x : NineLabels) (next : NineControl) : Prop where
  labels : x.w = 8 ∧ x.v = 16 ∧ x.u = 12 ∧ x.p = 5 ∧ x.h = 15 ∧
    x.g = 11 ∧ x.e = 9 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 0
  reflected : next.v.high = 0 ∧ next.u.high = 1 ∧ next.h.high = 1 ∧
    next.e.high = 0 ∧ next.a.high = 1 ∧ next.b.high = 1

/-- The coefficient9 branch retains its genuine reflected0/1 aliases.
W/P/G reflected bits absent from a profile remain constrained only by
the retained whole original cell and its bounded successor. -/
theorem completed_cell_profiles (x : NineLabels) (next : NineControl)
    (bounded : NineBounds next)
    (cell : NineCell completedControl x next) :
    NineCell completedControl x next ∧ NineBounds next ∧
      (CompletedSevenAt x next ∨ CompletedEightAt x next ∨ CompletedNineAt x next) := by
  obtain ⟨wBound, wBit, wReflected, wEmit, wLow⟩ := cell_data _ _ _ _ cell.w
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ cell.v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ cell.u
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [completedControl, emit] at wReflected wEmit wLow vReflected vEmit vLow
    uReflected uEmit uLow pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  have eUpper : x.e ≤ 9 := by omega
  have gLower : 9 ≤ x.g := by omega
  have related : x.e + 2 = x.g := by omega
  have modes : x.e = 7 ∨ x.e = 8 ∨ x.e = 9 := by omega
  refine ⟨cell, bounded, ?_⟩
  rcases modes with seven | eight | nine
  · left
    refine ⟨by omega, seven, by omega, by omega, ?_, ?_⟩
    · exact ⟨by omega, by omega, by omega⟩
    · omega
  · right
    left
    exact ⟨by omega, by omega⟩
  · right
    right
    exact ⟨by omega, by omega⟩

/-- The existing full trace supplies the same cut5 and its actual first
interior cell; no new state or earlier-history premise is selected. -/
theorem actual_completed_first_cell
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (entry : states 5 = completedControl) (interior : 5 < n) :
    ResidualTrace n parity states labels flags ∧ states 5 = completedControl ∧
      (CompletedSevenAt (labels 5) (states 6) ∨
       CompletedEightAt (labels 5) (states 6) ∨
       CompletedNineAt (labels 5) (states 6)) := by
  have bounded := trace.bounded 6 (by omega) (by omega)
  have cell := (trace.steps 5 (by omega) interior).1
  rw [entry] at cell
  exact ⟨trace, entry, (completed_cell_profiles (labels 5) (states 6) bounded cell).2.2⟩

/-- Direct even termination uses the real W/V/U/P center chain and the
H/G pair. The full E suffix contribution is14, not paired mass14. -/
theorem completed_even_residue
    (next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock completedControl next x center before after) :
    EvenCenterBlock completedControl next x center before after ∧
      x.e = 7 ∧ center.e = 0 ∧ (2 * x.e + center.e) % 3 = 2 := by
  have wEnd := block.w_end
  have vEnd := block.v_end
  have uEnd := block.u_end
  have pEnd := block.p_end
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, completedControl]
    at wEnd vEnd uEnd pEnd
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  simp [completedControl, emit] at hReflected hEmit hLow gReflected gEmit gLow
  have hEnd := block.h_end
  rw [block.pair_h.1.2.2.2.2] at hEnd
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, nextState,
    completedControl] at hEnd
  have gEnd := block.g_end
  rw [block.pair_g.1.2.2.2.2] at gEnd
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, nextState,
    completedControl] at gEnd
  have forced : x.h = 14 ∧ next.h.high = 1 ∧ x.g = 9 ∧
      next.g.high = 1 ∧ x.e = 7 ∧ center.e = 0 := by omega
  exact ⟨block, forced.2.2.2.2.1, forced.2.2.2.2.2, by omega⟩

/-- The odd block has no W pair. Its genuine W center/extra, V/U/P
pair-end equations force H17, hence G14/15 and E12/13, contradicting
the actual E incoming reflected0 cut. No inactive cell is synthesized. -/
theorem completed_odd_impossible
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock completedControl next lastState x
      hCenter gCenter last before after) : False := by
  have wEnd := block.w_end
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, completedControl]
    at wEnd
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ block.pair_v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ block.pair_u
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  simp [completedControl, emit] at vReflected vEmit vLow uReflected uEmit uLow
    pReflected pEmit pLow hReflected hEmit hLow gReflected gEmit gLow
    eReflected eEmit eLow
  have vEnd := block.v_end
  rw [block.pair_v.1.2.2.2.2] at vEnd
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, nextState,
    completedControl] at vEnd
  have uEnd := block.u_end
  rw [block.pair_u.1.2.2.2.2] at uEnd
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, nextState,
    completedControl] at uEnd
  have pEnd := block.p_end
  rw [block.pair_p.1.2.2.2.2] at pEnd
  simp [TerminalLink, Terminal, terminalExtra, terminalCenter, nextState,
    completedControl] at pEnd
  have forced : x.w = 8 ∧ x.v = 16 ∧ x.u = 13 ∧
      x.p = 7 ∧ x.h = 17 := by omega
  have eSmall : x.e ≤ 9 := by omega
  have eLarge : 12 ≤ x.e := by omega
  omega

/-- This is the length-zero endpoint of the proposed continuation law.
It retains the full existing trace; arbitrary positive lengths are not
covered by this theorem. -/
theorem actual_completed_terminal
    (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags)
    (trace : ResidualTrace 5 parity states labels flags)
    (entry : states 5 = completedControl) :
    ResidualTrace 5 parity states labels flags ∧ states 5 = completedControl ∧
      parity = .even ∧ ∃ center : LastFour,
        EvenCenterBlock completedControl (states 6) (labels 5) center
          (flags 5) (flags 7) ∧
        (labels 5).e = 7 ∧ center.e = 0 ∧
        (2 * (labels 5).e + center.e) % 3 = 2 := by
  cases parity with
  | even =>
    obtain ⟨center, block⟩ := trace.terminal
    rw [entry] at block
    exact ⟨trace, entry, rfl, center,
      completed_even_residue (states 6) (labels 5) center (flags 5) (flags 7) block⟩
  | odd =>
    obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
    rw [entry] at block
    exact False.elim (completed_odd_impossible (states 6) (states 7)
      (labels 5) hCenter gCenter last (flags 5) (flags 7) block)

/-- Exact successor of the E8 first cell. The three arguments are its
actual outgoing W/P/G reflected bits, not independently selected cuts. -/
def EightState (bw bp bg : Nat) : NineControl :=
  ⟨⟨1, 0, bw, Int.ofNat (8 + bw), true⟩,
    ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 1, -1, true⟩,
    ⟨1, 0, bp, Int.ofNat (5 + bp), true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨1, 1, bg, Int.ofNat bg, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩⟩

theorem completed_eight_state (x : NineLabels) (next : NineControl)
    (cell : NineCell completedControl x next)
    (profile : CompletedEightAt x next) :
    next = EightState next.w.high next.p.high next.g.high := by
  rcases profile.labels with ⟨xw, xv, xu, xp, xh, xg, xe, xa, xb, xd⟩
  rcases profile.reflected with ⟨bv, bu, bh, be, ba, bb⟩
  have bw := cell.w.1.2.2.1
  have bp := cell.p.1.2.2.1
  have bg := cell.g.1.2.2.1
  have wm : (8 + next.w.high) % 10 = 8 + next.w.high := by omega
  have pm : (5 + next.p.high) % 10 = 5 + next.p.high := by omega
  have gm : (10 + next.g.high) % 10 = next.g.high := by omega
  have sw := cell.w.1.2.2.2.2
  have sv := cell.v.1.2.2.2.2
  have su := cell.u.1.2.2.2.2
  have sp := cell.p.1.2.2.2.2
  have sh := cell.h.1.2.2.2.2
  have sg := cell.g.1.2.2.2.2
  have se := cell.e.1.2.2.2.2
  have sa := cell.a.1.2.2.2.2
  have sb := cell.b.1.2.2.2.2
  simp [completedControl, nextState, xw, xv, xu, xp, xh, xg, xe, xa, xb,
    bv, bu, bh, be, ba, bb, wm, pm, gm] at sw sv su sp sh sg se sa sb
  cases next
  simp only [EightState, NineControl.mk.injEq]
  exact ⟨sw, sv, su, sp, sh, sg, se, sa, sb⟩

/-- Minimal common fields of the state forced by the next genuine cell.
W/V/U and the unused reflected P bit remain outside this trap predicate. -/
structure EightDeadAt (s : NineControl) : Prop where
  p_low : s.p.low = 0
  p_delay : s.p.delay.toNat ≤ 1
  h_low : s.h.low = 0
  h_high : s.h.high = 1
  g_low : s.g.low = 1
  g_delay : s.g.delay.toNat = 2 + s.g.high
  e_low : s.e.low = 0
  e_high : s.e.high = 1
  a_low : s.a.low = 1
  a_high : s.a.high = 0
  b_low : s.b.low = 1
  b_high : s.b.high = 0

/-- The true E8 successor has no immediate even center. -/
theorem eight_even_impossible
    (bw bp bg : Nat) (next : NineControl) (x : NineLabels)
    (center : LastFour) (before after : HighFlags)
    (block : EvenCenterBlock (EightState bw bp bg) next x center before after) :
    False := by
  have wEnd := block.w_end
  have vEnd := block.v_end
  simp [EightState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at wEnd vEnd
  omega

/-- The true odd center forces V8/U17/P16/H12, contradicting the
unchanged H incoming reflected0. The W center is used as a center. -/
theorem eight_odd_impossible
    (bw bp bg : Nat) (bwBit : bw ≤ 1) (bpBit : bp ≤ 1)
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (EightState bw bp bg) next lastState x
      hCenter gCenter last before after) : False := by
  have wEnd := block.w_end
  simp [EightState, TerminalLink, Terminal, terminalExtra, terminalCenter] at wEnd
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ block.pair_v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ block.pair_u
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  simp [EightState, emit] at vReflected vEmit vLow uReflected uEmit uLow
    pReflected pEmit pLow hReflected hEmit hLow
  have vEnd := block.v_end
  rw [block.pair_v.1.2.2.2.2] at vEnd
  simp [EightState, TerminalLink, Terminal, terminalExtra, terminalCenter, nextState]
    at vEnd
  have uEnd := block.u_end
  rw [block.pair_u.1.2.2.2.2] at uEnd
  simp [EightState, TerminalLink, Terminal, terminalExtra, terminalCenter, nextState]
    at uEnd
  have forced : bw = 0 ∧ x.w = 0 ∧ x.v = 8 ∧ x.u = 17 ∧
      x.p = 16 ∧ bp = 1 ∧ x.h = 12 := by omega
  omega

/-- Every genuine next cell of an E8 successor enters the same trap,
including all W/P/G reflected alternatives allowed by that cell. -/
theorem eight_next_dead
    (bw bp bg : Nat) (bwBit : bw ≤ 1) (bpBit : bp ≤ 1) (bgBit : bg ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (EightState bw bp bg) x next) :
    NineCell (EightState bw bp bg) x next ∧
      x.e = 4 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 9 ∧ EightDeadAt next := by
  obtain ⟨wBound, wBit, wReflected, wEmit, wLow⟩ := cell_data _ _ _ _ cell.w
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ cell.v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ cell.u
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [EightState, emit] at wReflected wEmit wLow vReflected vEmit vLow
    uReflected uEmit uLow pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  have forced : bp = 0 ∧ bg = 1 ∧ x.v = 9 ∧ x.u = 9 ∧
      x.p = 0 ∧ x.h = 5 ∧ x.g = 12 ∧ x.e = 4 ∧ x.a = 9 ∧
      x.b = 9 ∧ x.d = 9 ∧ next.h.high = 1 ∧ next.e.high = 1 ∧
      next.a.high = 0 ∧ next.b.high = 0 := by omega
  have pZero : x.p = 0 := forced.2.2.2.2.1
  have gTwelve : x.g = 12 := forced.2.2.2.2.2.2.1
  have pDelay := congrArg (fun s : State => s.delay.toNat) cell.p.1.2.2.2.2
  have gDelay := congrArg (fun s : State => s.delay.toNat) cell.g.1.2.2.2.2
  simp [EightState, nextState, pZero] at pDelay
  simp [EightState, nextState, gTwelve] at gDelay
  have trapped : EightDeadAt next := by
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨cell, by omega, by omega, by omega, by omega, trapped⟩

private theorem eight_dead_h_lower
    (s next : NineControl) (x : NineLabels)
    (bounded : NineBounds s) (trapped : EightDeadAt s)
    (hCell : OriginalCell s.h x.h next.h x.g)
    (gCell : OriginalCell s.g x.g next.g x.e)
    (eCell : OriginalCell s.e x.e next.e x.a)
    (aCell : OriginalCell s.a x.a next.a x.b)
    (bCell : OriginalCell s.b x.b next.b x.d)
    (dLow : x.d ≤ 9) : 13 ≤ x.h := by
  rcases bounded with ⟨bw, bv, bu, bp, bh, bg, be, ba, bb⟩
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ hCell
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ gCell
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ eCell
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ aCell
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ bCell
  have oldGbit := bg.2.2.1
  simp [emit, bh.1, bg.1, be.1, ba.1, bb.1,
    trapped.h_low, trapped.h_high, trapped.g_low, trapped.g_delay,
    trapped.e_low, trapped.e_high, trapped.a_low, trapped.a_high,
    trapped.b_low, trapped.b_high] at hReflected hEmit gReflected gEmit
      eReflected eEmit aReflected aEmit bReflected bEmit
  omega

theorem eight_dead_cell_impossible
    (s next : NineControl) (x : NineLabels)
    (bounded : NineBounds s) (trapped : EightDeadAt s)
    (cell : NineCell s x next) : False := by
  have lower := eight_dead_h_lower s next x bounded trapped
    cell.h cell.g cell.e cell.a cell.b cell.low
  have pEnd := bounded.2.2.2.1.1
  have pEmit := cell.p.2
  have remainder := Nat.mod_lt (x.p + s.p.low) (by decide : 0 < 10)
  simp [emit, pEnd] at pEmit
  have delay := trapped.p_delay
  omega

theorem eight_dead_even_impossible
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags) (bounded : NineBounds s)
    (trapped : EightDeadAt s)
    (block : EvenCenterBlock s next x center before after) : False := by
  have lower := eight_dead_h_lower s next x bounded trapped
    block.pair_h block.pair_g block.pair_e block.pair_a block.pair_b block.d_pair_low
  have pEnd := bounded.2.2.2.1.1
  have pExtra := block.p_end.2.1
  have remainder := Nat.mod_lt (x.p + s.p.low) (by decide : 0 < 10)
  simp [terminalExtra, pEnd] at pExtra
  have delay := trapped.p_delay
  omega

theorem eight_dead_odd_impossible
    (s next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds s) (trapped : EightDeadAt s)
    (block : OddCenterBlock s next lastState x hCenter gCenter last before after) :
    False := by
  have lower := eight_dead_h_lower s next x bounded trapped
    block.pair_h block.pair_g block.pair_e block.pair_a block.pair_b block.d_pair_low
  have pEnd := bounded.2.2.2.1.1
  have pEmit := block.pair_p.2
  have remainder := Nat.mod_lt (x.p + s.p.low) (by decide : 0 < 10)
  simp [emit, pEnd] at pEmit
  have delay := trapped.p_delay
  omega

/-- An arbitrary-length complete ResidualTrace cannot take E8 at the
named cut5 entry. Length6 uses its true terminal directly; length7 uses
the forced trap terminal; every longer trace contains the trapped cell.
No upper bound on continuation length or reachability assumption is added. -/
theorem actual_completed_eight_impossible
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (entry : states 5 = completedControl) (interior : 5 < n)
    (eight : (labels 5).e = 8) : False := by
  have first := (trace.steps 5 (by omega) interior).1
  rw [entry] at first
  have modes := (completed_cell_profiles (labels 5) (states 6)
    (trace.bounded 6 (by omega) (by omega)) first).2.2
  have profile : CompletedEightAt (labels 5) (states 6) := by
    rcases modes with seven | selected | nine
    · have impossible := seven.e
      omega
    · exact selected
    · have impossible := nine.labels.2.2.2.2.2.2.1
      omega
  have stateSix := completed_eight_state (labels 5) (states 6) first profile
  have bwBit := first.w.1.2.2.1
  have bpBit := first.p.1.2.2.1
  have bgBit := first.g.1.2.2.1
  by_cases atSix : n = 6
  · subst n
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rw [stateSix] at block
      exact eight_even_impossible _ _ _ _ _ _ _ _ block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rw [stateSix] at block
      exact eight_odd_impossible _ _ _ bwBit bpBit _ _ _ _ _ _ _ _ block
  · have sixth : 6 < n := by omega
    have second := (trace.steps 6 (by omega) sixth).1
    rw [stateSix] at second
    have forced := eight_next_dead _ _ _ bwBit bpBit bgBit
      (labels 6) (states 7) second
    have trapped : EightDeadAt (states 7) := forced.2.2.2.2.2
    have bounded := trace.bounded 7 (by omega) (by omega)
    by_cases atSeven : n = 7
    · subst n
      cases parity with
      | even =>
        obtain ⟨center, block⟩ := trace.terminal
        exact eight_dead_even_impossible _ _ _ _ _ _ bounded trapped block
      | odd =>
        obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
        exact eight_dead_odd_impossible _ _ _ _ _ _ _ _ _ bounded trapped block
    · have seventh : 7 < n := by omega
      exact eight_dead_cell_impossible _ _ _ bounded trapped
        (trace.steps 7 (by omega) seventh).1

end Direct196Nongrowth.KFourCompletedControlResidue
