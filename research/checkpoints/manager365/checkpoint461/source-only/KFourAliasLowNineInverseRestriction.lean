import P196.Direct196Nongrowth.KFourCompletedAliasInverseExit

/-!
The H9 branch of the SAME E4 alias exit has a different full-port successor.
This source proves a uniform interior/true-terminal obstruction for its
four-balance older inverse. It never casts the successor to NineReturnState
or NeutralNineLockAt. Source9, the alternative X14 inverse and all other
exit profiles remain explicit. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourAliasLowNineInverseRestriction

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

/-- Both free W/P reflected cuts and the B neutral cut remain parameters. -/
def LowNineEscapeState (ww pp bRef : Nat) : NineControl :=
  ⟨⟨1, 0, ww, Int.ofNat (1 + ww), true⟩,
    ⟨0, 0, 0, -1, true⟩,
    ⟨0, 1, 1, -1, true⟩,
    ⟨1, 1, pp, Int.ofNat (2 + pp), true⟩,
    ⟨0, 0, 1, -1, true⟩,
    ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, 0, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, bRef, -1, true⟩⟩

/-- The original H9 exit supplies the full next state, without fixing either
new W/P reflected cut. This is not the old E9 return control. -/
theorem alias_low_nine_successor
    (bRef : Nat) (label : NineLabels) (next : NineControl)
    (bounded : NineBounds (AliasNineState 0 1 0 1 1 bRef))
    (cell : NineCell (AliasNineState 0 1 0 1 1 bRef) label next)
    (hNine : label.h = 9) :
    NineCell (AliasNineState 0 1 0 1 1 bRef) label next ∧
    label.w = 1 ∧ label.v = 7 ∧ label.u = 15 ∧ label.p = 12 ∧
    label.g = 9 ∧ label.e = 4 ∧ label.a = 9 ∧ label.b = 9 ∧
    next = LowNineEscapeState next.w.high next.p.high bRef := by
  have bBit : bRef ≤ 1 := by
    simpa [AliasNineState] using bounded.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨wb, wr, wq, wl, wd, we⟩ := grow_data _ _ _ _ cell.w rfl
  obtain ⟨vb, vr, vq, vl, ve⟩ := flat_data _ _ _ _ cell.v rfl
  obtain ⟨ub, ur, uq, ul, ue⟩ := flat_data _ _ _ _ cell.u rfl
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ := grow_data _ _ _ _ cell.p rfl
  obtain ⟨hb, hr, hq, hl, he⟩ := flat_data _ _ _ _ cell.h rfl
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ := grow_data _ _ _ _ cell.g rfl
  obtain ⟨eb, er, eqf, el, ee⟩ := flat_data _ _ _ _ cell.e rfl
  obtain ⟨ab, ar, aq, al, ae⟩ := flat_data _ _ _ _ cell.a rfl
  obtain ⟨bb, br, bq, bl, be⟩ := flat_data _ _ _ _ cell.b rfl
  simp [AliasNineState] at wq wl wd we vq vl ve uq ul ue
    pq pl pd pe hq hl he gq gl gd ge eqf el ee aq al ae bq bl be
  have values : label.w = 1 ∧ label.v = 7 ∧ label.u = 15 ∧
      label.p = 12 ∧ label.g = 9 ∧ label.e = 4 ∧ label.a = 9 ∧
      label.b = 9 ∧ next.v.high = 0 ∧ next.u.high = 1 ∧
      next.h.high = 1 ∧ next.g.high = 1 ∧ next.e.high = 0 ∧
      next.a.high = 0 ∧ next.b.high = bRef := by omega
  rcases values with ⟨xw, xv, xu, xp, xg, xe, xa, xb,
    vh, uh, hh, gh, eh, ah, bh⟩
  have wm : (1 + next.w.high) % 10 = 1 + next.w.high := by omega
  have pm : (12 + next.p.high) % 10 = 2 + next.p.high := by omega
  have sw := cell.w.1.2.2.2.2
  have sv := cell.v.1.2.2.2.2
  have su := cell.u.1.2.2.2.2
  have sp := cell.p.1.2.2.2.2
  have sh := cell.h.1.2.2.2.2
  have sg := cell.g.1.2.2.2.2
  have se := cell.e.1.2.2.2.2
  have sa := cell.a.1.2.2.2.2
  have sb := cell.b.1.2.2.2.2
  simp [AliasNineState, nextState, xw, xv, xu, xp, hNine, xg, xe,
    xa, xb, vh, uh, hh, gh, eh, ah, bh, wm, pm] at sw sv su sp sh sg se sa sb
  have same : next = LowNineEscapeState next.w.high next.p.high bRef := by
    cases next
    simp only [LowNineEscapeState, NineControl.mk.injEq]
    exact ⟨sw, sv, su, sp, sh, sg, se, sa, sb⟩
  exact ⟨cell, xw, xv, xu, xp, xg, xe, xa, xb, same⟩

/-- The genuine P/H/G cells retain the neutral H9 and G9 aliases. -/
private theorem low_nine_middle
    (ww pp bRef : Nat) (label : NineLabels) (next : NineControl)
    (pBit : pp ≤ 1)
    (pCell : OriginalCell (LowNineEscapeState ww pp bRef).p label.p next.p label.h)
    (hCell : OriginalCell (LowNineEscapeState ww pp bRef).h label.h next.h label.g)
    (gCell : OriginalCell (LowNineEscapeState ww pp bRef).g label.g next.g label.e) :
    label.h = 9 ∧ label.g = 9 ∧ label.e = 0 ∧ label.p = 6 + 9 * pp ∧
    next.h.low = 0 ∧ next.h.high = 1 ∧ next.g.low = 1 ∧
    next.g.high = 1 ∧ next.g.delay.toNat = 0 := by
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ := grow_data _ _ _ _ pCell rfl
  obtain ⟨hb, hr, hq, hl, he⟩ := flat_data _ _ _ _ hCell rfl
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ := grow_data _ _ _ _ gCell rfl
  simp [LowNineEscapeState] at pq pl pd pe hq hl he gq gl gd ge
  have digit := Nat.mod_lt (label.p + 1) (show 0 < 10 by decide)
  have hBound : label.h ≤ 12 := by omega
  have hNine : label.h = 9 := by omega
  exact ⟨hNine, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-- A genuine interior successor forces E0 and B's reflected0. The free W/P
cuts select W=5/7/14/16 through one exact affine equation, not a census. -/
theorem low_nine_escape_step
    (ww pp bRef : Nat) (label : NineLabels) (next : NineControl)
    (bounded : NineBounds (LowNineEscapeState ww pp bRef))
    (cell : NineCell (LowNineEscapeState ww pp bRef) label next) :
    NineCell (LowNineEscapeState ww pp bRef) label next ∧
    bRef = 0 ∧ label.h = 9 ∧ label.g = 9 ∧ label.e = 0 ∧
    label.p = 6 + 9 * pp ∧ label.u = 12 + 5 * pp ∧
    label.v = 6 + 2 * pp ∧ label.w = 5 + 2 * pp + 9 * ww ∧
    5 ≤ label.w := by
  have wBit : ww ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.1.2.2.1
  have pBit : pp ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.2.2.2.1.2.2.1
  obtain ⟨hNine, gNine, eZero, pWord, hl, hh, gl, gh, gd⟩ :=
    low_nine_middle ww pp bRef label next pBit cell.p cell.h cell.g
  obtain ⟨wb, wr, wq, wl, wd, we⟩ := grow_data _ _ _ _ cell.w rfl
  obtain ⟨vb, vr, vq, vl, ve⟩ := flat_data _ _ _ _ cell.v rfl
  obtain ⟨ub, ur, uq, ul, ue⟩ := flat_data _ _ _ _ cell.u rfl
  obtain ⟨eb, er, eqf, el, ee⟩ := flat_data _ _ _ _ cell.e rfl
  obtain ⟨ab, ar, aq, al, ae⟩ := flat_data _ _ _ _ cell.a rfl
  obtain ⟨bb, br, bq, bl, be⟩ := flat_data _ _ _ _ cell.b rfl
  simp [LowNineEscapeState] at wq wl wd we vq vl ve uq ul ue
    eqf el ee aq al ae bq bl be
  have aBound : label.a ≤ 1 := by omega
  have bBound : label.b ≤ 4 := by omega
  have bZero : bRef = 0 := by omega
  have uWord : label.u = 12 + 5 * pp := by omega
  have vWord : label.v = 6 + 2 * pp := by omega
  have wWord : label.w = 5 + 2 * pp + 9 * ww := by omega
  exact ⟨cell, bZero, hNine, gNine, eZero, pWord, uWord, vWord,
    wWord, by omega⟩

/-- The even terminal uses W's genuine center output and the next two true
center equations. The impossible U quotient is at the SAME center. -/
theorem low_nine_escape_even_impossible
    (ww pp bRef : Nat) (next : NineControl) (label : NineLabels)
    (center : LastFour) (before after : HighFlags)
    (bounded : NineBounds (LowNineEscapeState ww pp bRef))
    (block : EvenCenterBlock (LowNineEscapeState ww pp bRef)
      next label center before after) : False := by
  have wClosed := block.w_end.1
  have wCenter := block.w_end.2.2
  have vCenter := block.v_end.2.2
  have uCenter := block.u_end.1
  simp [Terminal, LowNineEscapeState] at wClosed
  have wZero : ww = 0 := by omega
  simp [terminalCenter, LowNineEscapeState, wZero] at wCenter vCenter
  simp [Terminal, LowNineEscapeState] at uCenter
  omega

/-- The odd terminal retains the paired P/H/G cells and true P/H/G center
outputs. P's center is12, H's is4, contradicting the SAME G center quotient. -/
theorem low_nine_escape_odd_impossible
    (ww pp bRef : Nat) (next lastState : NineControl) (label : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds (LowNineEscapeState ww pp bRef))
    (block : OddCenterBlock (LowNineEscapeState ww pp bRef)
      next lastState label hCenter gCenter last before after) : False := by
  have pBit : pp ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.2.2.2.1.2.2.1
  obtain ⟨hNine, gNine, eZero, pWord, hl, hh, gl, gh, gd⟩ :=
    low_nine_middle ww pp bRef label next pBit
      block.pair_p block.pair_h block.pair_g
  obtain ⟨ub, ur, uq, ul, ue⟩ := flat_data _ _ _ _ block.pair_u rfl
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ := grow_data _ _ _ _ block.pair_p rfl
  simp [LowNineEscapeState] at uq ul ue pq pl pd pe
  have uClosed : next.u.low = next.u.high := block.u_end.1.2
  have pZero : pp = 0 := by omega
  have pClosed : next.p.low = next.p.high := block.p_end.1.2
  have pLow : next.p.low = 0 := by omega
  have pHigh : next.p.high = 0 := by omega
  have pDelay : next.p.delay.toNat = 6 := by omega
  have pGrowing : next.p.overflow = 1 := by
    simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow block.pair_p.1.2.2.2.2
  have hFlat : next.h.overflow = 0 := by
    simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow block.pair_h.1.2.2.2.2
  have pCenter := block.p_end.2.2
  have hOutput := block.h_end.2.2
  have gClosed := block.g_end.1
  simp [terminalCenter, pGrowing, pDelay] at pCenter
  simp [terminalCenter, hFlat, hl] at hOutput
  simp [Terminal, gl, gh] at gClosed
  omega

/-- Every complete trace reaches an actual next cell from this named control;
both terminal parities were discharged above, without an extra room premise. -/
theorem residual_low_nine_escape
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) (trace : ResidualTrace n parity states labels flags)
    (i ww pp bRef : Nat) (lower : 3 ≤ i) (upper : i ≤ n)
    (entry : states i = LowNineEscapeState ww pp bRef) :
    ResidualTrace n parity states labels flags ∧ i < n ∧
    NineCell (LowNineEscapeState ww pp bRef) (labels i) (states (i + 1)) ∧
    bRef = 0 ∧ (labels i).h = 9 ∧ (labels i).g = 9 ∧ (labels i).e = 0 ∧
    (labels i).p = 6 + 9 * pp ∧ (labels i).u = 12 + 5 * pp ∧
    (labels i).v = 6 + 2 * pp ∧ (labels i).w = 5 + 2 * pp + 9 * ww ∧
    5 ≤ (labels i).w := by
  have bounded : NineBounds (LowNineEscapeState ww pp bRef) := by
    simpa only [entry] using trace.bounded i lower (by omega)
  have strict : i < n := by
    by_contra failure
    have same : i = n := by omega
    subst i
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rw [entry] at block
      exact low_nine_escape_even_impossible ww pp bRef _ _ _ _ _
        bounded block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rw [entry] at block
      exact low_nine_escape_odd_impossible ww pp bRef _ _ _ _ _ _ _ _
        bounded block
  have cell : NineCell (LowNineEscapeState ww pp bRef)
      (labels i) (states (i + 1)) := by
    simpa only [entry] using (trace.steps i lower strict).1
  exact ⟨trace, strict, low_nine_escape_step ww pp bRef _ _ bounded cell⟩

/-- Full older inverse at an arbitrary column. The reflectedX1 source9
alias is allowed; it is not removed by a parity convention. -/
structure FourBalanceInverseAt
    (i : Nat) (wq zq yq xq rq : Nat → Nat)
    (zs ys xs rs : Nat → State) : Prop where
  cells :
    OriginalCell (rs i) (rq i) (rs (i + 1)) (xq i) ∧
    OriginalCell (xs i) (xq i) (xs (i + 1)) (yq i) ∧
    OriginalCell (ys i) (yq i) (ys (i + 1)) (zq i) ∧
    OriginalCell (zs i) (zq i) (zs (i + 1)) (wq i)
  modes : (rs i).overflow = 1 ∧ (xs i).overflow = 0 ∧
    (ys i).overflow = 0 ∧ (zs i).overflow = 0
  z_ports : (zs i).low = 0 ∧ (zs i).high = 0
  y_ports : (ys i).low = 1 ∧ (ys i).high = 1
  x_ports : (xs i).low = 0 ∧ (xs i).high = 1
  r_bits : (rs i).low ≤ 1 ∧ (rs i).high ≤ 1
  r_balance : (rs i).delay.toNat + (rs i).low = 4 + (rs i).high

/-- The R bound and three true flat equations force W≤1, including X9/Y9. -/
theorem four_balance_inverse_w_le_one
    (i : Nat) (wq zq yq xq rq : Nat → Nat)
    (zs ys xs rs : Nat → State)
    (inverse : FourBalanceInverseAt i wq zq yq xq rq zs ys xs rs) :
    FourBalanceInverseAt i wq zq yq xq rq zs ys xs rs ∧ wq i ≤ 1 := by
  obtain ⟨rCell, xCell, yCell, zCell⟩ := inverse.cells
  obtain ⟨rb, rr, rqf, rl, rd, re⟩ :=
    grow_data _ _ _ _ rCell inverse.modes.1
  obtain ⟨xb, xr, xqf, xl, xe⟩ :=
    flat_data _ _ _ _ xCell inverse.modes.2.1
  obtain ⟨yb, yr, yqf, yl, ye⟩ :=
    flat_data _ _ _ _ yCell inverse.modes.2.2.1
  obtain ⟨zb, zr, zqf, zl, ze⟩ :=
    flat_data _ _ _ _ zCell inverse.modes.2.2.2
  have rBits := inverse.r_bits
  have balance := inverse.r_balance
  have zPorts := inverse.z_ports
  have yPorts := inverse.y_ports
  have xPorts := inverse.x_ports
  have digit := Nat.mod_lt (rq i + (rs i).low) (show 0 < 10 by decide)
  have xBound : xq i ≤ 14 := by omega
  have yNine : yq i = 9 := by omega
  have zZero : zq i = 0 := by omega
  exact ⟨inverse, by omega⟩

/-- A complete trace cannot contain this full control together with the
four-balance inverse, at any index or in either true-center parity. -/
theorem residual_low_nine_four_balance_impossible
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) (trace : ResidualTrace n parity states labels flags)
    (i ww pp bRef : Nat) (lower : 3 ≤ i) (upper : i ≤ n)
    (entry : states i = LowNineEscapeState ww pp bRef)
    (wq zq yq xq rq : Nat → Nat) (zs ys xs rs : Nat → State)
    (inverse : FourBalanceInverseAt i wq zq yq xq rq zs ys xs rs)
    (matching : wq i = (labels i).w) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, wWord, wLower⟩ :=
    residual_low_nine_escape n parity states labels flags trace
      i ww pp bRef lower upper entry
  have wUpper := (four_balance_inverse_w_le_one i wq zq yq xq rq
    zs ys xs rs inverse).2
  omega

/-- The SAME alias inlet and its next true cells supply the four-balance
inverse when the H9 branch selects W-next1/X-next9. No new carry bit is assumed. -/
theorem alias_low_nine_four_inverse
    (i pRef gRef bRef : Nat) (label : NineLabels) (next : NineControl)
    (wq zq yq xq rq sq : Nat → Nat) (zs ys xs rs ss : Nat → State)
    (step : AliasNineStepAt pRef gRef bRef label next)
    (matching : wq i = label.w)
    (inverse : AliasInverseTwoColumnsAt i wq zq yq xq rq sq zs ys xs rs ss)
    (gOne : gRef = 1) (wOne : wq (i + 1) = 1) (xNine : xq (i + 1) = 9)
    (further :
      OriginalCell (rs (i + 2)) (rq (i + 2)) (rs (i + 3)) (xq (i + 2)) ∧
      OriginalCell (xs (i + 2)) (xq (i + 2)) (xs (i + 3)) (yq (i + 2)) ∧
      OriginalCell (ys (i + 2)) (yq (i + 2)) (ys (i + 3)) (zq (i + 2)) ∧
      OriginalCell (zs (i + 2)) (zq (i + 2)) (zs (i + 3)) (wq (i + 2))) :
    FourBalanceInverseAt (i + 2) wq zq yq xq rq zs ys xs rs := by
  obtain ⟨_, _, pZero, _, _, _, zLow, zHigh, yLow, yHigh,
      xLow, xHigh, _, rLow, rBalance, _⟩ :=
    alias_inverse_next_phase i pRef gRef bRef label next
      wq zq yq xq rq sq zs ys xs rs ss step matching inverse
  obtain ⟨_, rCell, xCell, yCell, zCell⟩ := inverse.cells i (Or.inl rfl)
  obtain ⟨_, rNext, xNext, yNext, zNext⟩ :=
    inverse.cells (i + 1) (Or.inr rfl)
  have rGrowing : (rs (i + 1)).overflow = 1 := by
    simpa only [nextState, inverse.modes.2.1] using
      congrArg State.overflow rCell.1.2.2.2.2
  have xFlat : (xs (i + 1)).overflow = 0 := by
    simpa only [nextState, inverse.modes.2.2.1] using
      congrArg State.overflow xCell.1.2.2.2.2
  have yFlat : (ys (i + 1)).overflow = 0 := by
    simpa only [nextState, inverse.modes.2.2.2.1] using
      congrArg State.overflow yCell.1.2.2.2.2
  have zFlat : (zs (i + 1)).overflow = 0 := by
    simpa only [nextState, inverse.modes.2.2.2.2] using
      congrArg State.overflow zCell.1.2.2.2.2
  obtain ⟨rb, rr, rqf, rl, rd, re⟩ := grow_data _ _ _ _ rNext rGrowing
  obtain ⟨xb, xr, xqf, xl, xe⟩ := flat_data _ _ _ _ xNext xFlat
  obtain ⟨yb, yr, yqf, yl, ye⟩ := flat_data _ _ _ _ yNext yFlat
  obtain ⟨zb, zr, zqf, zl, ze⟩ := flat_data _ _ _ _ zNext zFlat
  have oldRBit := inverse.r_bits.2
  have currentRBit := rCell.1.2.2.1
  have zZero : zq (i + 1) = 0 := by omega
  have yNine : yq (i + 1) = 9 := by omega
  have rWord : rq (i + 1) = 4 + 9 * (rs (i + 1)).high := by omega
  refine ⟨further, ?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, rr⟩, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [nextState, rGrowing] using
      congrArg State.overflow rNext.1.2.2.2.2
  · simpa only [nextState, xFlat] using
      congrArg State.overflow xNext.1.2.2.2.2
  · simpa only [nextState, yFlat] using
      congrArg State.overflow yNext.1.2.2.2.2
  · simpa only [nextState, zFlat] using
      congrArg State.overflow zNext.1.2.2.2.2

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

/-- The complete parent remains first. Only its H9 exit is narrowed; all other
E9/E4 profiles, both center parities and the actual source9/18 modes remain. -/
structure LowNineActualRestrictionAt
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat) : Prop where
  retained : ZeroModeAliasExitAt t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef
  h9 : gRef = 1 → columnSum h U 10 = 9 →
    (controlAt J (witnessWords L W U K J d e g h p u v w) 11) =
      LowNineEscapeState
        (controlAt J (witnessWords L W U K J d e g h p u v w) 11).w.high
        (controlAt J (witnessWords L W U K J d e g h p u v w) 11).p.high
        (controlAt J (witnessWords L W U K J d e g h p u v w) 8).b.high ∧
    11 < J / 2 ∧
    (controlAt J (witnessWords L W U K J d e g h p u v w) 8).b.high = 0 ∧
    columnSum x J 10 = 14 ∧
    (columnSum r R 10 = 9 ∨ columnSum r R 10 = 18) ∧
    carry (columnSum x J) 11 = 1 ∧
    (actualState R (columnSum r R) 11).delay.toNat +
      carry (columnSum r R) 11 = 9 + carry (columnSum r R) (R - 11) ∧
    columnSum h U 11 = 9 ∧ columnSum g W 11 = 9 ∧
    columnSum e L 11 = 0 ∧
    columnSum p K 11 =
      6 + 9 * (controlAt J (witnessWords L W U K J d e g h p u v w) 11).p.high ∧
    columnSum u K 11 =
      12 + 5 * (controlAt J (witnessWords L W U K J d e g h p u v w) 11).p.high ∧
    columnSum v K 11 =
      6 + 2 * (controlAt J (witnessWords L W U K J d e g h p u v w) 11).p.high ∧
    columnSum w J 11 =
      5 + 2 * (controlAt J (witnessWords L W U K J d e g h p u v w) 11).p.high +
        9 * (controlAt J (witnessWords L W U K J d e g h p u v w) 11).w.high ∧
    5 ≤ columnSum w J 11

/-- The index11 room, all four older cells and every incoming port are supplied
by the SAME retained actual histories. Neither a new predecessor nor a new
terminal/flat-mode premise is introduced. -/
theorem same_zero_mode_low_nine_inverse
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : ZeroModeAliasExitAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    ZeroModeAliasExitAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef := by
  refine ⟨given, ⟨given, ?_⟩⟩
  intro gOne hNine
  let words := witnessWords L W U K J d e g h p u v w
  let states := controlAt J words
  let labels := labelsAt words
  let flags := flagsAt words
  have raw := given.retained
  have supplied := given.supplied_exit
  have trace : ResidualTrace (J / 2) parity states labels flags :=
    supplied.relative.trace
  have actualPZero : (states 9).p.high = 0 := by
    rw [← raw.p_actual]
    exact given.p_zero
  have actualGOne : (states 9).g.high = 1 := by
    rw [← raw.g_actual]
    exact gOne
  have ports := given.one_ports gOne
  have wwZero : (states 10).w.high = 0 := ports.1
  have ppOne : (states 10).p.high = 1 := ports.2
  have hSelected : (labels 10).h = 9 := hNine
  have profiles : AliasOneExitBranches (states 10).g.high (labels 10) :=
    given.one_profiles gOne
  have ggOne : (states 10).g.high = 1 := by
    rcases profiles with nine | zero | low | high <;> omega
  have cell := supplied.relative.cell
  have bounded := supplied.relative.modes.bounded
  rw [actualPZero, actualGOne, wwZero, ppOne, ggOne] at cell bounded
  obtain ⟨_, wOne, _, _, _, _, _, _, _, entry⟩ :=
    alias_low_nine_successor (states 8).b.high (labels 10)
      (states 11) bounded cell hSelected
  have upper : 11 ≤ J / 2 := by
    have domain := supplied.relative.domain
    omega
  obtain ⟨_, strict, nextCell, bZero, hNext, gNext, eNext,
      pNext, uNext, vNext, wNext, wLower⟩ :=
    residual_low_nine_escape (J / 2) parity states labels flags trace
      11 (states 11).w.high (states 11).p.high (states 8).b.high
      (by decide) upper entry
  have inverse := (same_zero_mode_two_column_inlet t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef raw).2
  have rRoom := raw.room
  have widths := raw.width
  have rFurther := same_actual_map_cell (orbit 196 (t - 13)) R J r x
    raw.r_canonical raw.r_map 11 (by omega) (by omega)
  have xFurther := same_actual_map_cell (orbit 196 (t - 12)) J J x y
    raw.x_canonical raw.x_map 11 (by omega) (by omega)
  have yFurther := same_actual_map_cell (orbit 196 (t - 11)) J J y z
    raw.y_canonical raw.y_map 11 (by omega) (by omega)
  have zFurther := same_actual_map_cell (orbit 196 (t - 10)) J J z w
    raw.incoming.canonical raw.incoming.same_digits 11 (by omega) (by omega)
  have xNotNine : columnSum x J 10 ≠ 9 := by
    intro xNine
    have four := alias_low_nine_four_inverse 9
      (states 9).p.high (states 9).g.high (states 8).b.high
      (labels 9) (states 10)
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R) (columnSum s R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R))
      (actualState R (columnSum s R))
      raw.retained.alias.relative.transfer rfl inverse actualGOne
      wOne xNine ⟨rFurther, xFurther, yFurther, zFurther⟩
    exact residual_low_nine_four_balance_impossible
      (J / 2) parity states labels flags trace
      11 (states 11).w.high (states 11).p.high (states 8).b.high
      (by decide) upper entry
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R))
      four rfl
  obtain ⟨zTen, yTen, xChoice, zLow, zHigh, yLow, yHigh, xHigh⟩ :=
    given.one_inverse gOne
  have xFourteen : columnSum x J 10 = 14 := by omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rBalance, _⟩ :=
    alias_inverse_next_phase 9
      (states 9).p.high (states 9).g.high (states 8).b.high
      (labels 9) (states 10)
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R) (columnSum s R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R))
      (actualState R (columnSum s R))
      raw.retained.alias.relative.transfer rfl inverse
  obtain ⟨_, rTenCell, xTenCell, _, _⟩ := inverse.cells 10 (Or.inr rfl)
  obtain ⟨rb, rr, rqf, rl, rd, re⟩ :=
    grow_data _ _ _ _ rTenCell raw.r_ending
  have rCurrentHigh : (actualState R (columnSum r R) 10).high ≤ 1 :=
    raw.r_next_reflected
  have rCurrentLow : (actualState R (columnSum r R) 10).low ≤ 1 :=
    raw.r_map.carry_bounds 10 (by omega)
  have rChoice : columnSum r R 10 = 9 ∨ columnSum r R 10 = 18 := by omega
  have rNextBalance :
      (actualState R (columnSum r R) 11).delay.toNat +
        (actualState R (columnSum r R) 11).low =
      9 + (actualState R (columnSum r R) 11).high := by omega
  obtain ⟨xb, xr, xqf, xl, xe⟩ :=
    flat_data _ _ _ _ xTenCell raw.x_ending
  have xTenLow : (actualState J (columnSum x J) 10).low = 0 :=
    raw.x_cuts.2.2.1
  have xNextLow : carry (columnSum x J) 11 = 1 := by
    change (actualState J (columnSum x J) 11).low = 1
    omega
  exact ⟨entry, strict, bZero, xFourteen, rChoice, xNextLow,
    rNextBalance, hNext, gNext, eNext, pNext, uNext, vNext, wNext, wLower⟩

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

/-- The original27 inputs and the whole supplied callback remain literal;
only the new necessary H9 restriction is appended to the SAME final tuple. -/
theorem actual_original16_low_nine_inverse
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
                  d e g h p u v w z y x r s parity bits pRef gRef) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_zero_mode_alias_exit
        t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
        h p U K history terminal third previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit⟩ := branches parity alias
  have narrowed := same_zero_mode_low_nine_inverse t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef exit
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, narrowed.1, narrowed.2⟩

end Direct196Nongrowth.KFourAliasLowNineInverseRestriction
