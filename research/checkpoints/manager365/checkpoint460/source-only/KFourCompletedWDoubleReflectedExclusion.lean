import P196.Direct196Nongrowth.KFourCompletedWZeroModeHistory

/-!
A uniform two-column obstruction for the SAME completed-alias inverse rows.
The scalar OriginalCell projections are copied literally from the selected
ZeroModeHistory source. No new actual row or carry bit is chosen.
SOURCE_ONLY_UNCOMPILED. No enumeration or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWDoubleReflectedExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourCompletedWZeroModeHistory
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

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

/-- Complete two-column inverse maps. The S row and both of its cells
remain present even though the contradiction already follows from R/X/Y/Z. -/
structure AliasInverseTwoColumnsAt
    (i : Nat) (wq zq yq xq rq sq : Nat → Nat)
    (zs ys xs rs ss : Nat → State) : Prop where
  cells : ∀ a, a = i ∨ a = i + 1 →
    OriginalCell (ss a) (sq a) (ss (a + 1)) (rq a) ∧
    OriginalCell (rs a) (rq a) (rs (a + 1)) (xq a) ∧
    OriginalCell (xs a) (xq a) (xs (a + 1)) (yq a) ∧
    OriginalCell (ys a) (yq a) (ys (a + 1)) (zq a) ∧
    OriginalCell (zs a) (zq a) (zs (a + 1)) (wq a)
  modes : (ss i).overflow = 0 ∧ (rs i).overflow = 1 ∧
    (xs i).overflow = 0 ∧ (ys i).overflow = 0 ∧ (zs i).overflow = 0
  z_ports : (zs i).low = 0 ∧ (zs i).high = 1
  y_ports : (ys i).low = 0 ∧ (ys i).high = 1
  x_ports : (xs i).low = 1 ∧ (xs i).high = 0
  r_bits : (rs i).low ≤ 1 ∧ (rs i).high ≤ 1
  r_balance : (rs i).delay.toNat + (rs i).low = 2 + (rs i).high

/-- At any index, the original alias transfer with both reflected bits1
cannot be followed by the supplied genuine next inverse column. The
neutral9 possibilities are removed only by their exact quotient equations. -/
theorem alias_step_inverse_not_both_one
    (i pRef gRef bRef : Nat) (label : NineLabels) (next : NineControl)
    (wq zq yq xq rq sq : Nat → Nat) (zs ys xs rs ss : Nat → State)
    (step : AliasNineStepAt pRef gRef bRef label next)
    (matching : wq i = label.w)
    (inverse : AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss) :
    AliasNineStepAt pRef gRef bRef label next ∧
    AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss ∧
    pRef + gRef ≤ 1 := by
  have notBoth : ¬ (pRef = 1 ∧ gRef = 1) := by
    intro both
    have actualOutput : wq i = 8 := by
      have output := step.coefficients.1
      omega
    obtain ⟨sCell, rCell, xCell, yCell, zCell⟩ :=
      inverse.cells i (Or.inl rfl)
    obtain ⟨sNextCell, rNextCell, xNextCell, yNextCell, zNextCell⟩ :=
      inverse.cells (i + 1) (Or.inr rfl)
    obtain ⟨zBound, zNextBit, zQuotient, zLow, zEmit⟩ :=
      flat_data (zs i) (zs (i + 1)) (zq i) (wq i)
        zCell inverse.modes.2.2.2.2
    obtain ⟨yBound, yNextBit, yQuotient, yLow, yEmit⟩ :=
      flat_data (ys i) (ys (i + 1)) (yq i) (zq i)
        yCell inverse.modes.2.2.2.1
    obtain ⟨xBound, xNextBit, xQuotient, xLow, xEmit⟩ :=
      flat_data (xs i) (xs (i + 1)) (xq i) (yq i)
        xCell inverse.modes.2.2.1
    have zInlet := inverse.z_ports
    have yInlet := inverse.y_ports
    have xInlet := inverse.x_ports
    have zForced : zq i = 14 ∧ (zs (i + 1)).low = 1 ∧
        (zs (i + 1)).high = 0 := by omega
    have yForced : yq i = 17 ∧ (ys (i + 1)).low = 1 ∧
        (ys (i + 1)).high = 0 := by omega
    have xForced : xq i = 8 ∧ (xs (i + 1)).low = 0 ∧
        (xs (i + 1)).high = 0 := by omega
    obtain ⟨rBound, rNextBit, rQuotient, rLow, rDelay, rEmit⟩ :=
      grow_data (rs i) (rs (i + 1)) (rq i) (xq i)
        rCell inverse.modes.2.1
    have rBits := inverse.r_bits
    have rBalance := inverse.r_balance
    have genuineSource : rq i = 6 + 9 * (rs i).high := by omega
    have delayLower : 5 ≤ (rs (i + 1)).delay.toNat := by omega
    have rGrowing : (rs (i + 1)).overflow = 1 := by
      have transition := congrArg State.overflow rCell.1.2.2.2.2
      simpa only [nextState, inverse.modes.2.1] using transition
    obtain ⟨rnBound, rnBit, rnQuotient, rnLow, rnDelay, rnEmit⟩ :=
      grow_data (rs (i + 1)) (rs (i + 1 + 1))
        (rq (i + 1)) (xq (i + 1)) rNextCell rGrowing
    have xLower : 5 ≤ xq (i + 1) := by omega
    have xFlat : (xs (i + 1)).overflow = 0 := by
      have transition := congrArg State.overflow xCell.1.2.2.2.2
      simpa only [nextState, inverse.modes.2.2.1] using transition
    obtain ⟨xnBound, xnBit, xnQuotient, xnLow, xnEmit⟩ :=
      flat_data (xs (i + 1)) (xs (i + 1 + 1))
        (xq (i + 1)) (yq (i + 1)) xNextCell xFlat
    have yNextQuotient := yNextCell.1.2.2.2.1
    have yUpper : yq (i + 1) ≤ 9 := by omega
    have xUpper : xq (i + 1) ≤ 4 := by omega
    omega
  have pBit := step.source_bits.1
  have gBit := step.source_bits.2.1
  exact ⟨step, inverse, by omega⟩

private theorem same_actual_map_cell
    (n K R : Nat) (a b : Nat → Nat)
    (canonical : Canonical n a K)
    (incoming : SameIncomingDigits a b K R)
    (i : Nat) (sourceRoom : i < K) (targetRoom : i < R) :
    OriginalCell (actualState K (columnSum a K) i) (columnSum a K i)
      (actualState K (columnSum a K) (i + 1)) (columnSum b R i) := by
  have admissible : Admissible K (columnSum a K) :=
    NormalizationBridge.canonical_admissible _ _ _ canonical
  exact ⟨Direct196Overflow.AZeroFullColumns.actual_transition_full
      K (columnSum a K) admissible i sourceRoom,
    (Direct196Overflow.AZeroFullColumns.actual_emit_full
      K (columnSum a K) admissible i sourceRoom).trans
        (incoming.columns i targetRoom)⟩

/-- All ten OriginalCell records at indices9/10 come from the existing
actual maps and their intrinsic widths. No new room or carry assumption. -/
theorem same_zero_mode_two_column_inlet
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    AliasInverseTwoColumnsAt 9
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R) (columnSum s R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R))
      (actualState R (columnSum s R)) := by
  have rRoom := given.room
  have equalWidth := given.width
  refine ⟨given, ?_⟩
  refine
    { cells := ?_
      modes := ?_
      z_ports := ⟨given.z_cuts.1, given.z_cuts.2.1⟩
      y_ports := ⟨given.y_cuts.1, given.y_cuts.2.1⟩
      x_ports := ⟨given.x_cuts.1, given.x_cuts.2.1⟩
      r_bits := ⟨given.r_map.carry_bounds 9 (by omega),
        given.r_map.carry_bounds (R - 9) (by omega)⟩
      r_balance := given.r_core.delay9 }
  · intro a selected
    have lowRoom : a < R := by rcases selected with same | next <;> omega
    have largeRoom : a < J := by omega
    exact
      ⟨same_actual_map_cell (orbit 196 (t - 14)) R R s r
          given.s_canonical given.s_map a lowRoom lowRoom,
       same_actual_map_cell (orbit 196 (t - 13)) R J r x
          given.r_canonical given.r_map a lowRoom largeRoom,
       same_actual_map_cell (orbit 196 (t - 12)) J J x y
          given.x_canonical given.x_map a largeRoom largeRoom,
       same_actual_map_cell (orbit 196 (t - 11)) J J y z
          given.y_canonical given.y_map a largeRoom largeRoom,
       same_actual_map_cell (orbit 196 (t - 10)) J J z w
          given.incoming.canonical given.incoming.same_digits a largeRoom largeRoom⟩
  · exact ⟨given.s_ending, given.r_ending, given.x_ending,
      given.y_ending, given.incoming.ending⟩

/-- Only the correlated11/X9=8 arm is removed. Whole actual history,
all same-row reflection guards and both original true centers remain. -/
theorem same_zero_mode_reflected_pair
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    pRef + gRef ≤ 1 ∧ columnSum y J 9 = 16 ∧ columnSum x J 9 = 7 ∧
    columnSum r R 9 = 5 + 9 * carry (columnSum r R) (R - 9) := by
  have inverse := (same_zero_mode_two_column_inlet t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef given).2
  let words := witnessWords L W U K J d e g h p u v w
  have originalStep := given.retained.alias.relative.transfer
  have result := alias_step_inverse_not_both_one 9
    (controlAt J words 9).p.high (controlAt J words 9).g.high
    (controlAt J words 8).b.high (labelsAt words 9) (controlAt J words 10)
    (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
    (columnSum r R) (columnSum s R)
    (actualState J (columnSum z J)) (actualState J (columnSum y J))
    (actualState J (columnSum x J)) (actualState R (columnSum r R))
    (actualState R (columnSum s R)) originalStep rfl inverse
  have bitSum : pRef + gRef ≤ 1 := by
    rw [given.p_actual, given.g_actual]
    exact result.2.2
  have tenth := given.tenth_modes.1 bitSum
  have rTenth := given.r_tenth
  exact ⟨given, bitSum, tenth.1, tenth.2, by omega⟩

open Direct196Nongrowth.KFourCompletedWJointResidues
open Direct196Nongrowth.KFourCompletedWOddSuffix
open Direct196Nongrowth.KFourCompletedWBoundaryDefect
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourJointPhaseElevenTransport

/-- The full original27 result stays first. This extends only its existing
completed-alias callback with the actual two-column exclusion; no selector,
center contradiction or full K4 result is introduced. -/
theorem actual_original16_zero_mode_reflected_pair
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
                columnSum r R 9 = 5 + 9 * carry (columnSum r R) (R - 9)) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_zero_mode_history t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory⟩ := branches parity alias
  have narrowed := same_zero_mode_reflected_pair t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef actualHistory
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef,
    narrowed.1, narrowed.2⟩

end Direct196Nongrowth.KFourCompletedWDoubleReflectedExclusion
