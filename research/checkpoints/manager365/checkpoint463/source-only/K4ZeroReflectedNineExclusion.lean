import P196.Direct196Nongrowth.KFourAliasLowNineEscapeExclusion

/-!
The zero/zero reflected E9 profile has no full residual continuation.
The proof retains every free W/P/B cut. Its actual successor has a P
output at most10, while the SAME H/G/E/A cells exclude H9 and H10.
The genuine even P-center extra and odd P pair give the same bound.
This removes only gRef0 with the next G reflected bit0; it neither
identifies the distinct gRef1/E9 profile nor closes the K4 callback.
SOURCE_ONLY_UNCOMPILED; no search, enumeration, native or parent replay.
-/
namespace Direct196Nongrowth.KFourZeroReflectedNineExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourAliasNineExitRelation
open Direct196Nongrowth.KFourCompletedWZeroModeHistory
open Direct196Nongrowth.KFourCompletedWDoubleReflectedExclusion
open Direct196Nongrowth.KFourCompletedWFirstReflectedZero
open Direct196Nongrowth.KFourCompletedAliasInverseExit
open Direct196Nongrowth.KFourAliasLowNineInverseRestriction
open Direct196Nongrowth.KFourAliasLowNineEscapeExclusion

set_option autoImplicit false
set_option Elab.async false

private theorem flat_data
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) (flat : s.overflow = 0) :
    x ≤ 18 ∧ next.high ≤ 1 ∧
    (x + next.high) / 10 = s.high ∧
    next.low = (x + s.low) / 10 ∧
    y = (x + s.low) % 10 + (x + next.high) % 10 := by
  refine ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, ?_, ?_⟩
  · simpa only [nextState] using congrArg State.low cell.1.2.2.2.2
  · simpa only [emit, flat, if_true] using cell.2.symm

private theorem grow_data
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) (growing : s.overflow = 1) :
    x ≤ 18 ∧ next.high ≤ 1 ∧
    (x + next.high) / 10 = s.high ∧
    next.low = (x + s.low) / 10 ∧
    next.delay.toNat = (x + next.high) % 10 ∧
    y = (x + s.low) % 10 + s.delay.toNat := by
  refine ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, ?_, ?_, ?_⟩
  · simpa only [nextState] using congrArg State.low cell.1.2.2.2.2
  · have delayed := congrArg State.delay cell.1.2.2.2.2
    simpa [nextState, growing] using congrArg Int.toNat delayed
  · simpa [emit, growing] using cell.2.symm

structure ZeroReflectedNineBlockedAt (s : NineControl) : Prop where
  modes : s.p.overflow = 1 ∧ s.h.overflow = 0 ∧
    s.g.overflow = 1 ∧ s.e.overflow = 0 ∧ s.a.overflow = 0
  p : s.p.low = 0 ∧ s.p.high ≤ 1 ∧ s.p.delay.toNat = s.p.high
  h : s.h.low = 0 ∧ s.h.high = 1
  g : s.g.low = 0 ∧ s.g.delay.toNat = 5 + s.g.high
  e : s.e.low = 1 ∧ s.e.high = 0
  a : s.a.low = 1 ∧ s.a.high = 0

theorem zero_reflected_nine_next
    (ww pp bRef : Nat) (label : NineLabels) (next : NineControl)
    (bounded : NineBounds (AliasNineState 0 0 ww pp 0 bRef))
    (cell : NineCell (AliasNineState 0 0 ww pp 0 bRef) label next) :
    NineCell (AliasNineState 0 0 ww pp 0 bRef) label next ∧
    pp = 0 ∧ label.p = 0 ∧ label.h = 2 ∧ label.g = 5 ∧ label.e = 9 ∧
    ZeroReflectedNineBlockedAt next := by
  have pair := (original_alias_nine_pair_modes 0 0 ww pp 0 bRef
    label next bounded cell).2
  have eNine : label.e = 9 := by
    rcases pair.e_modes with four | nine
    · have impossible := pair.four four
      omega
    · exact nine
  obtain ⟨gRoom, pWord, hWord, gWord, hHigh, hLow,
    gLow, pLow, eLow, exceptional⟩ := pair.nine eNine
  obtain ⟨aNine, bNine, dWord, eHigh, aHigh, bHigh, aLow, bLow⟩ :=
    pair.common
  have pBit : pp ≤ 1 := by
    simpa [AliasNineState] using bounded.2.2.2.1.2.2.1
  have pZero : pp = 0 := by
    by_contra failure
    have pOne : pp = 1 := by omega
    have impossible := exceptional ⟨pOne, rfl, rfl⟩
    omega
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ cell.p rfl
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ :=
    grow_data _ _ _ _ cell.g rfl
  have actualP : label.p = 0 := by omega
  have actualG : label.g = 5 := by omega
  refine ⟨cell, pZero, actualP, by omega, actualG, eNine, ?_⟩
  refine ⟨?_, ⟨by omega, pr, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨eLow, eHigh⟩, ⟨aLow, aHigh⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.p.1.2.2.2.2
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.h.1.2.2.2.2
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.g.1.2.2.2.2
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.e.1.2.2.2.2
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.a.1.2.2.2.2


private theorem blocked_p_output_upper
    (s next : NineControl) (label : NineLabels)
    (blocked : ZeroReflectedNineBlockedAt s)
    (cell : OriginalCell s.p label.p next.p label.h) :
    label.h ≤ 10 := by
  obtain ⟨bound, reflected, quotient, ordinary, delayed, emitted⟩ :=
    grow_data _ _ _ _ cell blocked.modes.1
  have ports := blocked.p
  have digit := Nat.mod_lt label.p (show 0 < 10 by decide)
  simp only [ports.1, Nat.add_zero, ports.2.2] at emitted
  omega

private theorem blocked_tail_impossible
    (s next : NineControl) (label : NineLabels)
    (blocked : ZeroReflectedNineBlockedAt s)
    (upper : label.h ≤ 10)
    (hCell : OriginalCell s.h label.h next.h label.g)
    (gCell : OriginalCell s.g label.g next.g label.e)
    (eCell : OriginalCell s.e label.e next.e label.a)
    (aCell : OriginalCell s.a label.a next.a label.b) : False := by
  obtain ⟨pMode, hMode, gMode, eMode, aMode⟩ := blocked.modes
  obtain ⟨hb, hr, hq, hl, he⟩ := flat_data _ _ _ _ hCell hMode
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ := grow_data _ _ _ _ gCell gMode
  obtain ⟨eb, er, eqn, el, ee⟩ := flat_data _ _ _ _ eCell eMode
  obtain ⟨ab, ar, aq, al, ae⟩ := flat_data _ _ _ _ aCell aMode
  have hp := blocked.h
  have gp := blocked.g
  have ep := blocked.e
  have ap := blocked.a
  have hModes : label.h = 9 ∨ label.h = 10 := by omega
  rcases hModes with nine | ten
  · have trueNext : next.h.high = 1 := by omega
    have gNine : label.g = 9 := by omega
    have eLower : 14 ≤ label.e := by omega
    omega
  · have gSmall : label.g = 0 ∨ label.g = 1 := by omega
    have trueCurrent : s.g.high = 0 := by omega
    have eModes : label.e = 5 ∨ label.e = 6 := by omega
    have aLower : 11 ≤ label.a := by omega
    omega

theorem blocked_nine_cell_impossible
    (s next : NineControl) (label : NineLabels)
    (blocked : ZeroReflectedNineBlockedAt s)
    (cell : NineCell s label next) : False := by
  exact blocked_tail_impossible s next label blocked
    (blocked_p_output_upper s next label blocked cell.p)
    cell.h cell.g cell.e cell.a

theorem blocked_nine_even_impossible
    (s next : NineControl) (label : NineLabels) (center : LastFour)
    (before after : HighFlags) (blocked : ZeroReflectedNineBlockedAt s)
    (block : EvenCenterBlock s next label center before after) : False := by
  have pGrowing := blocked.modes.1
  have ports := blocked.p
  have extra := block.p_end.2.1
  simp [terminalExtra, pGrowing, ports.1, ports.2.2] at extra
  have digit := Nat.mod_lt label.p (show 0 < 10 by decide)
  have upper : label.h ≤ 10 := by omega
  exact blocked_tail_impossible s next label blocked upper
    block.pair_h block.pair_g block.pair_e block.pair_a

theorem blocked_nine_odd_impossible
    (s next lastState : NineControl) (label : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (blocked : ZeroReflectedNineBlockedAt s)
    (block : OddCenterBlock s next lastState label
      hCenter gCenter last before after) : False := by
  exact blocked_tail_impossible s next label blocked
    (blocked_p_output_upper s next label blocked block.pair_p)
    block.pair_h block.pair_g block.pair_e block.pair_a

theorem residual_zero_reflected_nine_impossible
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (i ww pp bRef : Nat) (lower : 3 ≤ i) (atOrBefore : i ≤ n)
    (entry : states i = AliasNineState 0 0 ww pp 0 bRef) : False := by
  have exit := residual_alias_nine_exit n parity states labels flags
    trace i lower atOrBefore 0 0 ww pp 0 bRef entry
  obtain ⟨_, _, _, _, _, _, blocked⟩ :=
    zero_reflected_nine_next ww pp bRef (labels i) (states (i + 1))
      exit.modes.bounded exit.cell
  have nextLower : 3 ≤ i + 1 := by omega
  have nextUpper : i + 1 ≤ n := by
    have domain := exit.domain
    omega
  by_cases strict : i + 1 < n
  · exact blocked_nine_cell_impossible _ _ _ blocked
      (trace.steps (i + 1) nextLower strict).1
  · have same : i + 1 = n := by omega
    have terminalBlocked : ZeroReflectedNineBlockedAt (states n) := by
      simpa only [same] using blocked
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      exact blocked_nine_even_impossible _ _ _ _ _ _ terminalBlocked block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      exact blocked_nine_odd_impossible _ _ _ _ _ _ _ _ _ terminalBlocked block


theorem same_zero_mode_zero_reflected_nine_excluded
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    (gRef = 0 →
      (controlAt J (witnessWords L W U K J d e g h p u v w) 10).g.high = 1) := by
  refine ⟨given, ?_⟩
  intro gZero
  let words := witnessWords L W U K J d e g h p u v w
  let states := controlAt J words
  let labels := labelsAt words
  let flags := flagsAt words
  have raw := given.retained.retained
  have relative := given.retained.supplied_exit.relative
  have trace : ResidualTrace (J / 2) parity states labels flags := relative.trace
  have actualPZero : (states 9).p.high = 0 := by
    rw [← raw.p_actual]
    exact given.retained.p_zero
  have actualGZero : (states 9).g.high = 0 := by
    rw [← raw.g_actual]
    exact gZero
  have nextBit : (states 10).g.high ≤ 1 := by
    obtain ⟨wBound, vBound, uBound, pBound, hBound, gBound,
      eBound, aBound, bBound⟩ := relative.modes.bounded
    simpa [AliasNineState] using gBound.2.2.1
  by_contra failure
  have nextZero : (states 10).g.high = 0 := by omega
  have entry := relative.entry
  rw [actualPZero, actualGZero, nextZero] at entry
  exact residual_zero_reflected_nine_impossible
    (J / 2) parity states labels flags trace
    10 (states 10).w.high (states 10).p.high (states 8).b.high
    (by decide) (by have domain := relative.domain; omega) entry

open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourJointPhaseElevenTransport
open Direct196Nongrowth.KFourCompletedWJointResidues
open Direct196Nongrowth.KFourCompletedWOddSuffix
open Direct196Nongrowth.KFourCompletedWBoundaryDefect

theorem actual_original16_zero_reflected_nine_excluded
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g)
    (h p : Nat → Nat) (U K : Nat)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      ∃ (u v w : Nat → Nat) (J : Nat),
        SevenZeroNinePreviousAt t K p u ∧
        ThreeTenPreviousAt t K u v ∧
        columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum v K) 3) ∧
        TwelveSevenSixteenPreviousAt t K v w J ∧
        JointActualAt t L W U K J d e g h p u v w ∧
        (∀ (parity : CenterParity),
          CompletedAliasNineAt (J / 2) parity
            (controlAt J (witnessWords L W U K J d e g h p u v w))
            (labelsAt (witnessWords L W U K J d e g h p u v w))
            (flagsAt (witnessWords L W U K J d e g h p u v w)) →
          ∃ bits : CutInputs,
            ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
            FirstWJointConditions t J w bits ∧
            ∃ (z : Nat → Nat) (i : Nat),
              ActualWFlatIncomingAt t J z w ∧
              i < J / 2 ∧ columnSum w J i % 2 = 1 ∧
              carry (columnSum z J) i ≠
                carry (columnSum z J) (J - 1 - i) ∧
              ((bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧
                bits.xi.val = 1) → 5 ≤ i) ∧
              CoupledWBoundaryAt L W U K J d e g h p u v w z i ∧
              ¬ (bits.sigma.val = 1 ∧ bits.tau.val = 0 ∧ bits.xi.val = 1) ∧
              (∃ j : Nat, j < J / 2 ∧ j ≠ i ∧ columnSum w J j % 2 = 1) ∧
              bits.sigma.val = 0 ∧ bits.tau.val = 0 ∧ bits.xi.val = 0 ∧
              ∃ (y x r s : Nat → Nat) (R pRef gRef : Nat),
                ZeroModeIncomingHistoryAt t L W U K J R
                  d e g h p u v w z y x r s parity bits pRef gRef ∧
                pRef + gRef ≤ 1 ∧ columnSum y J 9 = 16 ∧
                columnSum x J 9 = 7 ∧
                columnSum r R 9 = 5 + 9 * carry (columnSum r R) (R - 9) ∧
                pRef = 0 ∧
                ZeroModeAliasExitAt t L W U K J R
                  d e g h p u v w z y x r s parity bits pRef gRef ∧
                LowNineActualRestrictionAt t L W U K J R
                  d e g h p u v w z y x r s parity bits pRef gRef ∧
                (gRef = 1 → columnSum h U 10 ≠ 9) ∧
                (gRef = 0 →
                  (controlAt J (witnessWords L W U K J d e g h p u v w) 10).g.high = 1)) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_low_nine_excluded
        t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
        h p U K history terminal third previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit, lowNine, hExcluded⟩ :=
      branches parity alias
  have nextG := same_zero_mode_zero_reflected_nine_excluded t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef lowNine
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit, nextG.1, hExcluded, nextG.2⟩
end Direct196Nongrowth.KFourZeroReflectedNineExclusion
