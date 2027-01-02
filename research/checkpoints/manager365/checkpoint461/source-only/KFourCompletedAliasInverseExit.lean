import P196.Direct196Nongrowth.KFourCompletedWFirstReflectedZero
import P196.Direct196Nongrowth.KFourAliasNineExitRelation

/-!
The SAME completed-alias exit is coupled to the genuine older inverse cells.
This source keeps both gRef modes and every neutral9 alias until its actual
emission contradicts a reflected quotient. No all-tail closure is claimed.
SOURCE_ONLY_UNCOMPILED. No enumeration, native run or parent replay.
-/
namespace Direct196Nongrowth.KFourCompletedAliasInverseExit

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourAliasNineExitRelation
open Direct196Nongrowth.KFourCompletedWZeroModeHistory
open Direct196Nongrowth.KFourCompletedWDoubleReflectedExclusion
open Direct196Nongrowth.KFourCompletedWFirstReflectedZero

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

/-- The actual inverse next phase bounds the growing X output and, in the
gRef1 arm, the SAME W output. Source9 is retained by the exact flat equations. -/
theorem alias_inverse_one_next_bounds
    (i pRef gRef bRef : Nat) (label : NineLabels) (next : NineControl)
    (wq zq yq xq rq sq : Nat → Nat) (zs ys xs rs ss : Nat → State)
    (step : AliasNineStepAt pRef gRef bRef label next)
    (matching : wq i = label.w)
    (inverse : AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss)
    (gOne : gRef = 1) :
    AliasNineStepAt pRef gRef bRef label next ∧
    AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss ∧
    pRef = 0 ∧ xq (i + 1) ≤ 15 ∧ yq (i + 1) ≤ 11 ∧
    zq (i + 1) ≤ 4 ∧ 1 ≤ wq (i + 1) ∧ wq (i + 1) ≤ 10 := by
  obtain ⟨_, _, pZero, _, _, _, zLow, zHigh, yLow, yHigh,
      xLow, xHigh, _, rLow, rBalance, _⟩ :=
    alias_inverse_next_phase i pRef gRef bRef label next
      wq zq yq xq rq sq zs ys xs rs ss step matching inverse
  obtain ⟨sCell, rCell, xCell, yCell, zCell⟩ := inverse.cells i (Or.inl rfl)
  obtain ⟨sNext, rNext, xNext, yNext, zNext⟩ :=
    inverse.cells (i + 1) (Or.inr rfl)
  have rGrowing : (rs (i + 1)).overflow = 1 := by
    have mode := congrArg State.overflow rCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.1] using mode
  have xFlat : (xs (i + 1)).overflow = 0 := by
    have mode := congrArg State.overflow xCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.2.1] using mode
  have yFlat : (ys (i + 1)).overflow = 0 := by
    have mode := congrArg State.overflow yCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.2.2.1] using mode
  have zFlat : (zs (i + 1)).overflow = 0 := by
    have mode := congrArg State.overflow zCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.2.2.2] using mode
  obtain ⟨rb, rr, rqf, rl, rd, re⟩ :=
    grow_data _ _ _ _ rNext rGrowing
  obtain ⟨xb, xr, xqf, xl, xe⟩ := flat_data _ _ _ _ xNext xFlat
  obtain ⟨yb, yr, yqf, yl, ye⟩ := flat_data _ _ _ _ yNext yFlat
  obtain ⟨zb, zr, zqf, zl, ze⟩ := flat_data _ _ _ _ zNext zFlat
  have rCurrentBit := rCell.1.2.2.1
  have digitBound := Nat.mod_lt (rq (i + 1) + (rs (i + 1)).low)
    (show 0 < 10 by decide)
  have xUpper : xq (i + 1) ≤ 15 := by omega
  have yUpper : yq (i + 1) ≤ 11 := by omega
  have zUpper : zq (i + 1) ≤ 4 := by omega
  exact ⟨step, inverse, pZero, xUpper, yUpper, zUpper, by omega, by omega⟩

/-- W-next10 would force the genuine R neutral9 alias with zero next delay.
The following SAME X9 would then emitY0 against the true Y reflected1 cut. -/
theorem alias_inverse_one_next_ten_impossible
    (i pRef gRef bRef : Nat) (label : NineLabels) (next : NineControl)
    (wq zq yq xq rq sq : Nat → Nat) (zs ys xs rs ss : Nat → State)
    (step : AliasNineStepAt pRef gRef bRef label next)
    (matching : wq i = label.w)
    (inverse : AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss)
    (gOne : gRef = 1)
    (rFurther : OriginalCell (rs (i + 2)) (rq (i + 2))
      (rs (i + 3)) (xq (i + 2)))
    (xFurther : OriginalCell (xs (i + 2)) (xq (i + 2))
      (xs (i + 3)) (yq (i + 2)))
    (yFurther : OriginalCell (ys (i + 2)) (yq (i + 2))
      (ys (i + 3)) (zq (i + 2))) :
    wq (i + 1) ≠ 10 := by
  intro ten
  obtain ⟨_, _, pZero, _, _, _, zLow, zHigh, yLow, yHigh,
      xLow, xHigh, _, rLow, rBalance, _⟩ :=
    alias_inverse_next_phase i pRef gRef bRef label next
      wq zq yq xq rq sq zs ys xs rs ss step matching inverse
  obtain ⟨sCell, rCell, xCell, yCell, zCell⟩ := inverse.cells i (Or.inl rfl)
  obtain ⟨sNext, rNext, xNext, yNext, zNext⟩ :=
    inverse.cells (i + 1) (Or.inr rfl)
  have rGrowing : (rs (i + 1)).overflow = 1 := by
    have mode := congrArg State.overflow rCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.1] using mode
  have xFlat : (xs (i + 1)).overflow = 0 := by
    have mode := congrArg State.overflow xCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.2.1] using mode
  have yFlat : (ys (i + 1)).overflow = 0 := by
    have mode := congrArg State.overflow yCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.2.2.1] using mode
  have zFlat : (zs (i + 1)).overflow = 0 := by
    have mode := congrArg State.overflow zCell.1.2.2.2.2
    simpa only [nextState, inverse.modes.2.2.2.2] using mode
  obtain ⟨zb, zr, zqf, zl, ze⟩ := flat_data _ _ _ _ zNext zFlat
  obtain ⟨yb, yr, yqf, yl, ye⟩ := flat_data _ _ _ _ yNext yFlat
  obtain ⟨xb, xr, xqf, xl, xe⟩ := flat_data _ _ _ _ xNext xFlat
  have zForced : zq (i + 1) = 4 ∧ (zs (i + 2)).high = 1 := by omega
  have yForced : yq (i + 1) = 11 ∧ (ys (i + 2)).high = 1 := by omega
  have xForced : xq (i + 1) = 15 ∧ (xs (i + 2)).low = 1 ∧
      (xs (i + 2)).high = 1 := by omega
  obtain ⟨rb, rr, rqf, rl, rd, re⟩ := grow_data _ _ _ _ rNext rGrowing
  have rLowBit := inverse.r_bits.2
  have rHighBit := rCell.1.2.2.1
  have genuineNeutral :
      rq (i + 1) = 9 ∧ (rs (i + 1)).low = 0 ∧
      (rs (i + 1)).high = 1 ∧ (rs (i + 2)).high = 1 ∧
      (rs (i + 2)).low = 0 ∧ (rs (i + 2)).delay.toNat = 0 := by omega
  have rFurtherGrowing : (rs (i + 2)).overflow = 1 := by
    have mode := congrArg State.overflow rNext.1.2.2.2.2
    simpa only [nextState, rGrowing] using mode
  have xFurtherFlat : (xs (i + 2)).overflow = 0 := by
    have mode := congrArg State.overflow xNext.1.2.2.2.2
    simpa only [nextState, xFlat] using mode
  obtain ⟨rfb, rfr, rfq, rflw, rfd, rfe⟩ :=
    grow_data _ _ _ _ rFurther rFurtherGrowing
  have digitBound := Nat.mod_lt (rq (i + 2) + (rs (i + 2)).low)
    (show 0 < 10 by decide)
  have xUpper : xq (i + 2) ≤ 9 := by omega
  obtain ⟨xfb, xfr, xfq, xfl, xfe⟩ :=
    flat_data _ _ _ _ xFurther xFurtherFlat
  have xNine : xq (i + 2) = 9 := by omega
  have yZero : yq (i + 2) = 0 := by omega
  have yFollowingBit := yFurther.1.2.2.1
  have yFollowingQuotient := yFurther.1.2.2.2.1
  omega


/-- The four surviving gRef1 forward profiles. Both genuine G9 aliases remain. -/
def AliasOneExitBranches (gg : Nat) (label : NineLabels) : Prop :=
  (label.e = 9 ∧ gg = 0 ∧ label.w = 2 ∧ label.v = 8 ∧
    label.u = 17 ∧ label.p = 15 ∧ label.h = 12 ∧ label.g = 5) ∨
  (label.e = 4 ∧ gg = 0 ∧ label.w = 1 ∧ label.v = 7 ∧
    label.u = 16 ∧ label.p = 13 ∧ label.h = 10 ∧ label.g = 0) ∨
  (label.e = 4 ∧ gg = 1 ∧ label.w = 1 ∧ label.v = 7 ∧
    label.u = 15 ∧ label.p = 12 ∧ label.h = 9 ∧ label.g = 9) ∨
  (label.e = 4 ∧ gg = 1 ∧ label.w = 2 ∧ label.v = 8 ∧
    label.u = 18 ∧ label.p = 17 ∧ label.h = 14 ∧ label.g = 9)

/-- Consume the complete original exit classification and its actual W bound.
No E9/E4 branch or reflected coefficient9 alternative is discarded by a cast. -/
theorem original_alias_one_bounded_exit
    (ww pp gg bRef : Nat) (label : NineLabels) (next : NineControl)
    (bounded : NineBounds (AliasNineState 0 1 ww pp gg bRef))
    (cell : NineCell (AliasNineState 0 1 ww pp gg bRef) label next)
    (positive : 1 ≤ label.w) (small : label.w ≤ 9) :
    NineCell (AliasNineState 0 1 ww pp gg bRef) label next ∧
    AliasNinePairModesAt 0 1 ww pp gg bRef label next ∧
    ww = 0 ∧ pp = 1 ∧ AliasOneExitBranches gg label := by
  have modes := (original_alias_nine_pair_modes 0 1 ww pp gg bRef
    label next bounded cell).2
  rcases bounded with ⟨wb, vb, ub, pb, hb, gb, eb, ab, bb⟩
  have wBit : ww ≤ 1 := by simpa [AliasNineState] using wb.2.2.1
  have pBit : pp ≤ 1 := by simpa [AliasNineState] using pb.2.2.1
  have gBit : gg ≤ 1 := by simpa [AliasNineState] using gb.2.2.1
  obtain ⟨wBound, wNextBit, wQuotient, wLow, wDelay, wEmit⟩ :=
    grow_data _ _ _ _ cell.w rfl
  obtain ⟨vBound, vNextBit, vQuotient, vLow, vEmit⟩ :=
    flat_data _ _ _ _ cell.v rfl
  obtain ⟨uBound, uNextBit, uQuotient, uLow, uEmit⟩ :=
    flat_data _ _ _ _ cell.u rfl
  simp [AliasNineState] at wQuotient wLow wDelay wEmit
    vQuotient vLow vEmit uQuotient uLow uEmit
  have result : ww = 0 ∧ pp = 1 ∧ AliasOneExitBranches gg label := by
    rcases modes.e_modes with four | nine
    · rcases modes.four four with ⟨gOne, gl, pl, el, alternatives⟩
      rcases alternatives with zero | one
      · rcases zero with ⟨ggZero, pWord, hWord, gWord, hh, hl⟩
        have profile : label.e = 4 ∧ gg = 0 ∧ label.w = 1 ∧ label.v = 7 ∧
            label.u = 16 ∧ label.p = 13 ∧ label.h = 10 ∧ label.g = 0 := by omega
        exact ⟨by omega, by omega, Or.inr (Or.inl profile)⟩
      · rcases one with ⟨ggOne, gWord, hh, gh, siblings⟩
        rcases siblings with low | high
        · rcases low with ⟨pWord, hWord, hl⟩
          have profile : label.e = 4 ∧ gg = 1 ∧ label.w = 1 ∧ label.v = 7 ∧
              label.u = 15 ∧ label.p = 12 ∧ label.h = 9 ∧ label.g = 9 := by omega
          exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inl profile))⟩
        · rcases high with ⟨pWord, hWord, hl⟩
          have profile : label.e = 4 ∧ gg = 1 ∧ label.w = 2 ∧ label.v = 8 ∧
              label.u = 18 ∧ label.p = 17 ∧ label.h = 14 ∧ label.g = 9 := by omega
          exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr profile))⟩
    · rcases modes.nine nine with
        ⟨sumBits, pWord, hWord, gWord, hh, hl, gl, pl, el, neutral⟩
      have profile : label.e = 9 ∧ gg = 0 ∧ label.w = 2 ∧ label.v = 8 ∧
          label.u = 17 ∧ label.p = 15 ∧ label.h = 12 ∧ label.g = 5 := by omega
      exact ⟨by omega, by omega, Or.inl profile⟩
  exact ⟨cell, modes, result⟩

open Direct196Nongrowth.KFourUnitFourPreviousImageCore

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


/-- Whole actual history and the original962 exit remain first. The new
restrictions are necessary; no successor recurrence or terminal closure is asserted. -/
structure ZeroModeAliasExitAt
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat) : Prop where
  retained : ZeroModeIncomingHistoryAt t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef
  p_zero : pRef = 0
  supplied_exit : CompletedAliasExitAt (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w))
  zero_return : gRef = 0 → columnSum e L 10 = 9
  one_ports : gRef = 1 →
    (controlAt J (witnessWords L W U K J d e g h p u v w) 10).w.high = 0 ∧
    (controlAt J (witnessWords L W U K J d e g h p u v w) 10).p.high = 1
  one_profiles : gRef = 1 →
    AliasOneExitBranches
      (controlAt J (witnessWords L W U K J d e g h p u v w) 10).g.high
      (labelsAt (witnessWords L W U K J d e g h p u v w) 10)
  one_inverse : gRef = 1 →
    columnSum z J 10 = 0 ∧ columnSum y J 10 = 9 ∧
    (columnSum x J 10 = 9 ∨ columnSum x J 10 = 14) ∧
    carry (columnSum z J) 11 = 0 ∧
    carry (columnSum z J) (J - 11) = columnSum w J 10 - 1 ∧
    carry (columnSum y J) 11 = 1 ∧ carry (columnSum y J) (J - 11) = 1 ∧
    carry (columnSum x J) (J - 11) = 1

/-- The SAME actual rows supply index11 from intrinsic width; no new time,
room, predecessor or center premise is added to the original callback. -/
theorem same_zero_mode_alias_exit
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    ZeroModeIncomingHistoryAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    ZeroModeAliasExitAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef := by
  have narrowed := same_zero_mode_first_reflected_zero t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef given
  have pZero : pRef = 0 := narrowed.2.2.2.2.2
  have inverse := (same_zero_mode_two_column_inlet t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef given).2
  let words := witnessWords L W U K J d e g h p u v w
  let states := controlAt J words
  let labels := labelsAt words
  let flags := flagsAt words
  have supplied := actual_completed_alias_exit (J / 2) parity states labels flags
    given.retained.alias
  have actualPZero : (states 9).p.high = 0 := by
    rw [← given.p_actual]
    exact pZero
  have returnNine : gRef = 0 → columnSum e L 10 = 9 := by
    intro gZero
    rcases supplied.relative.modes.e_modes with four | nine
    · have actualGOne := (supplied.relative.modes.four four).1
      have actualGZero : (states 9).g.high = 0 := by
        rw [← given.g_actual]
        exact gZero
      omega
    · exact nine
  have oneResult : gRef = 1 →
      (states 10).w.high = 0 ∧ (states 10).p.high = 1 ∧
      AliasOneExitBranches (states 10).g.high (labels 10) := by
    intro gOne
    have actualGOne : (states 9).g.high = 1 := by
      rw [← given.g_actual]
      exact gOne
    obtain ⟨_, _, _, xUpper, yUpper, zUpper, wLower, wUpper⟩ :=
      alias_inverse_one_next_bounds 9
        (states 9).p.high (states 9).g.high (states 8).b.high
        (labels 9) (states 10)
        (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
        (columnSum r R) (columnSum s R)
        (actualState J (columnSum z J)) (actualState J (columnSum y J))
        (actualState J (columnSum x J)) (actualState R (columnSum r R))
        (actualState R (columnSum s R))
        given.retained.alias.relative.transfer rfl inverse actualGOne
    have rRoom := given.room
    have widths := given.width
    have rFurther := same_actual_map_cell (orbit 196 (t - 13)) R J r x
      given.r_canonical given.r_map 11 (by omega) (by omega)
    have xFurther := same_actual_map_cell (orbit 196 (t - 12)) J J x y
      given.x_canonical given.x_map 11 (by omega) (by omega)
    have yFurther := same_actual_map_cell (orbit 196 (t - 11)) J J y z
      given.y_canonical given.y_map 11 (by omega) (by omega)
    have notTen := alias_inverse_one_next_ten_impossible 9
      (states 9).p.high (states 9).g.high (states 8).b.high
      (labels 9) (states 10)
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R) (columnSum s R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R))
      (actualState R (columnSum s R))
      given.retained.alias.relative.transfer rfl inverse actualGOne
      rFurther xFurther yFurther
    have wSmall : (labels 10).w ≤ 9 := by
      change columnSum w J 10 ≤ 9
      omega
    have wPositive : 1 ≤ (labels 10).w := wLower
    have cell := supplied.relative.cell
    have bounded := supplied.relative.modes.bounded
    rw [actualPZero, actualGOne] at cell bounded
    have restricted := original_alias_one_bounded_exit
      (states 10).w.high (states 10).p.high (states 10).g.high
      (states 8).b.high (labels 10) (states 11) bounded cell wPositive wSmall
    exact restricted.2.2
  refine ⟨given, ⟨given, pZero, supplied, returnNine,
    (fun gOne => ⟨(oneResult gOne).1, (oneResult gOne).2.1⟩), ?_, ?_⟩⟩
  · intro gOne
    exact (oneResult gOne).2.2
  · intro gOne
    have profiles := (oneResult gOne).2.2
    have wChoice : (labels 10).w = 1 ∨ (labels 10).w = 2 := by
      rcases profiles with nine | zero | low | high <;> omega
    have actualChoice : columnSum w J 10 = 1 ∨ columnSum w J 10 = 2 := wChoice
    obtain ⟨_, _, xCell, yCell, zCell⟩ := inverse.cells 10 (Or.inr rfl)
    obtain ⟨zb, zr, zqf, zl, ze⟩ :=
      flat_data _ _ _ _ zCell given.incoming.ending
    obtain ⟨yb, yr, yqf, yl, ye⟩ :=
      flat_data _ _ _ _ yCell given.y_ending
    obtain ⟨xb, xr, xqf, xl, xe⟩ :=
      flat_data _ _ _ _ xCell given.x_ending
    simp only [actualState] at zb zr zqf zl ze yb yr yqf yl ye
      xb xr xqf xl xe
    have zPorts := given.z_cuts
    have yPorts := given.y_cuts
    have xPorts := given.x_cuts
    have zZero : columnSum z J 10 = 0 := by omega
    have yNine : columnSum y J 10 = 9 := by omega
    have xModes : columnSum x J 10 = 9 ∨ columnSum x J 10 = 14 := by omega
    exact ⟨zZero, yNine, xModes, by omega, by omega,
      by omega, by omega, by omega⟩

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


/-- The unchanged original27 and SAME callback stay first; only its actual
next-exit record is appended. Both parity and all non-alias complements remain. -/
theorem actual_original16_zero_mode_alias_exit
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
                  d e g h p u v w z y x r s parity bits pRef gRef) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_zero_mode_first_reflected_zero
        t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
        h p U K history terminal third previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero⟩ := branches parity alias
  have supplied := same_zero_mode_alias_exit t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef actualHistory
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef,
    supplied.1, sumBits, yWord, xWord, rWord, pZero, supplied.2⟩

end Direct196Nongrowth.KFourCompletedAliasInverseExit
