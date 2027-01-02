import P196.Direct196Nongrowth.KFourCompletedWDoubleReflectedExclusion

/-!
The remaining pRef=1/gRef=0 mode conflicts with the SAME two inverse columns.
All source9 alternatives remain until the actual reflected equations reject
their small outputs. No arbitrary-tail or original K4 closure is claimed.
SOURCE_ONLY_UNCOMPILED. No enumeration or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWFirstReflectedZero

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourCompletedWZeroModeHistory
open Direct196Nongrowth.KFourCompletedWDoubleReflectedExclusion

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

/-- The same uniform inverse inlet excludes10 after the existing11
exclusion. Every genuine reflected bit at the next cut remains free. -/
theorem alias_step_inverse_first_zero
    (i pRef gRef bRef : Nat) (label : NineLabels) (next : NineControl)
    (wq zq yq xq rq sq : Nat → Nat) (zs ys xs rs ss : Nat → State)
    (step : AliasNineStepAt pRef gRef bRef label next)
    (matching : wq i = label.w)
    (inverse : AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss) :
    AliasNineStepAt pRef gRef bRef label next ∧
    AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss ∧
    pRef = 0 := by
  have atMostOne := (alias_step_inverse_not_both_one i pRef gRef bRef
    label next wq zq yq xq rq sq zs ys xs rs ss step matching inverse).2.2
  have notOne : pRef ≠ 1 := by
    intro pOne
    have gZero : gRef = 0 := by omega
    have actualOutput : wq i = 7 := by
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
    have zForced : zq i = 13 ∧ (zs (i + 1)).low = 1 ∧
        (zs (i + 1)).high = 1 := by omega
    have yForced : yq i = 16 ∧ (ys (i + 1)).low = 1 ∧
        (ys (i + 1)).high = 1 := by omega
    have xForced : xq i = 7 ∧ (xs (i + 1)).low = 0 ∧
        (xs (i + 1)).high = 1 := by omega
    obtain ⟨rBound, rNextBit, rQuotient, rLow, rDelay, rEmit⟩ :=
      grow_data (rs i) (rs (i + 1)) (rq i) (xq i)
        rCell inverse.modes.2.1
    have rBits := inverse.r_bits
    have rBalance := inverse.r_balance
    have genuineSource : rq i = 5 + 9 * (rs i).high := by omega
    have delayUpper : (rs (i + 1)).delay.toNat ≤ 6 := by omega
    have rGrowing : (rs (i + 1)).overflow = 1 := by
      have transition := congrArg State.overflow rCell.1.2.2.2.2
      simpa only [nextState, inverse.modes.2.1] using transition
    obtain ⟨rnBound, rnBit, rnQuotient, rnLow, rnDelay, rnEmit⟩ :=
      grow_data (rs (i + 1)) (rs (i + 1 + 1))
        (rq (i + 1)) (xq (i + 1)) rNextCell rGrowing
    have digitBound := Nat.mod_lt (rq (i + 1) + (rs (i + 1)).low)
      (show 0 < 10 by decide)
    have xUpper : xq (i + 1) ≤ 15 := by omega
    have yFlat : (ys (i + 1)).overflow = 0 := by
      have transition := congrArg State.overflow yCell.1.2.2.2.2
      simpa only [nextState, inverse.modes.2.2.2.1] using transition
    have xFlat : (xs (i + 1)).overflow = 0 := by
      have transition := congrArg State.overflow xCell.1.2.2.2.2
      simpa only [nextState, inverse.modes.2.2.1] using transition
    obtain ⟨ynBound, ynBit, ynQuotient, ynLow, ynEmit⟩ :=
      flat_data (ys (i + 1)) (ys (i + 1 + 1))
        (yq (i + 1)) (zq (i + 1)) yNextCell yFlat
    obtain ⟨xnBound, xnBit, xnQuotient, xnLow, xnEmit⟩ :=
      flat_data (xs (i + 1)) (xs (i + 1 + 1))
        (xq (i + 1)) (yq (i + 1)) xNextCell xFlat
    have zFollowingBit := zNextCell.1.2.2.1
    have zFollowingQuotient := zNextCell.1.2.2.2.1
    have zLower : 9 ≤ zq (i + 1) := by omega
    have yLower : 14 ≤ yq (i + 1) := by omega
    have xLower : 17 ≤ xq (i + 1) := by omega
    omega
  have pBit := step.source_bits.1
  exact ⟨step, inverse, by omega⟩

/-- Whole actual000 history and the existing11 exclusion remain first.
Only the additional10 arm is removed; gRef=0 and gRef=1 remain. -/
theorem same_zero_mode_first_reflected_zero
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    pRef + gRef ≤ 1 ∧ columnSum y J 9 = 16 ∧ columnSum x J 9 = 7 ∧
    columnSum r R 9 = 5 + 9 * carry (columnSum r R) (R - 9) ∧
    pRef = 0 := by
  have prior := same_zero_mode_reflected_pair t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef given
  have inverse := (same_zero_mode_two_column_inlet t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef given).2
  let words := witnessWords L W U K J d e g h p u v w
  have result := alias_step_inverse_first_zero 9
    (controlAt J words 9).p.high (controlAt J words 9).g.high
    (controlAt J words 8).b.high (labelsAt words 9) (controlAt J words 10)
    (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
    (columnSum r R) (columnSum s R)
    (actualState J (columnSum z J)) (actualState J (columnSum y J))
    (actualState J (columnSum x J)) (actualState R (columnSum r R))
    (actualState R (columnSum s R))
    given.retained.alias.relative.transfer rfl inverse
  have pZero : pRef = 0 := by
    rw [given.p_actual]
    exact result.2.2
  exact ⟨given, prior.2.1, prior.2.2.1, prior.2.2.2.1,
    prior.2.2.2.2, pZero⟩


/-- Exact next phase of the surviving inlet. It is not the old inlet:
the genuine X ports become0/1, and the R delay balance becomes5. -/
theorem alias_inverse_next_phase
    (i pRef gRef bRef : Nat) (label : NineLabels) (next : NineControl)
    (wq zq yq xq rq sq : Nat → Nat) (zs ys xs rs ss : Nat → State)
    (step : AliasNineStepAt pRef gRef bRef label next)
    (matching : wq i = label.w)
    (inverse : AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss) :
    AliasNineStepAt pRef gRef bRef label next ∧
    AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss ∧
    pRef = 0 ∧
    zq i = 12 + gRef ∧ yq i = 16 ∧ xq i = 7 ∧
    (zs (i + 1)).low = 1 ∧ (zs (i + 1)).high = 1 - gRef ∧
    (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = gRef ∧
    (xs (i + 1)).low = 0 ∧ (xs (i + 1)).high = 1 ∧
    rq i = 5 + 9 * (rs i).high ∧
    (rs (i + 1)).low = (rs i).high ∧
    (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
      5 + (rs (i + 1)).high ∧
    ¬ AliasInverseTwoColumnsAt (i + 1)
      wq zq yq xq rq sq zs ys xs rs ss := by
  have narrowed := alias_step_inverse_first_zero i pRef gRef bRef
    label next wq zq yq xq rq sq zs ys xs rs ss step matching inverse
  have pZero := narrowed.2.2
  have gBit := step.source_bits.2.1
  have actualOutput : wq i = 5 + gRef := by
    have output := step.coefficients.1
    omega
  obtain ⟨sCell, rCell, xCell, yCell, zCell⟩ :=
    inverse.cells i (Or.inl rfl)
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
  have zForced : zq i = 12 + gRef ∧ (zs (i + 1)).low = 1 ∧
      (zs (i + 1)).high = 1 - gRef := by omega
  have yForced : yq i = 16 ∧ (ys (i + 1)).low = 1 ∧
      (ys (i + 1)).high = gRef := by omega
  have xForced : xq i = 7 ∧ (xs (i + 1)).low = 0 ∧
      (xs (i + 1)).high = 1 := by omega
  obtain ⟨rBound, rNextBit, rQuotient, rLow, rDelay, rEmit⟩ :=
    grow_data (rs i) (rs (i + 1)) (rq i) (xq i)
      rCell inverse.modes.2.1
  have rBits := inverse.r_bits
  have rBalance := inverse.r_balance
  have genuineSource : rq i = 5 + 9 * (rs i).high := by omega
  have nextRLow : (rs (i + 1)).low = (rs i).high := by omega
  have nextRBalance : (rs (i + 1)).delay.toNat +
      (rs (i + 1)).low = 5 + (rs (i + 1)).high := by omega
  have noSameInlet : ¬ AliasInverseTwoColumnsAt (i + 1)
      wq zq yq xq rq sq zs ys xs rs ss := by
    intro repeated
    have repeatedXLow := repeated.x_ports.1
    omega
  exact ⟨step, inverse, pZero, zForced.1, yForced.1, xForced.1,
    zForced.2.1, zForced.2.2, yForced.2.1, yForced.2.2,
    xForced.2.1, xForced.2.2, genuineSource, nextRLow,
    nextRBalance, noSameInlet⟩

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

/-- The full original27 result and prior reflected-pair conclusion stay first.
Only pRef=1 is removed in its SAME completed-alias callback. The surviving
gRef alternatives do not supply a uniform tail or a center contradiction. -/
theorem actual_original16_zero_mode_first_reflected_zero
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
                pRef = 0) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_zero_mode_reflected_pair t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory, priorRestriction⟩ := branches parity alias
  have narrowed := same_zero_mode_first_reflected_zero t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef actualHistory
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef,
    narrowed.1, narrowed.2⟩

end Direct196Nongrowth.KFourCompletedWFirstReflectedZero
