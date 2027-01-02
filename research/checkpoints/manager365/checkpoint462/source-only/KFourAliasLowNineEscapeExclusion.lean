import P196.Direct196Nongrowth.KFourAliasLowNineInverseRestriction

/-!
The surviving H9 exit is incompatible with the SAME older inverse cells.
The four W/P modes are a proof split on the actual binary cuts, not a search.
Every coefficient9 current/next reflected cut is taken from its OriginalCell.
This removes only the H9 exit inside the supplied completed-alias callback.
SOURCE_ONLY_UNCOMPILED; no enumeration, native run or parent replay.
-/
namespace Direct196Nongrowth.KFourAliasLowNineEscapeExclusion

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

/-- All six leading next-row ports are consequences of the whole escape cell.
The two current W/P reflected bits remain free here. -/
structure LowNineNextPortsAt (ww pp : Nat) (next : NineControl) : Prop where
  modes : next.w.overflow = 1 ∧ next.v.overflow = 0 ∧
    next.u.overflow = 0 ∧ next.p.overflow = 1 ∧
    next.h.overflow = 0 ∧ next.g.overflow = 1
  w : next.w.low = ww ∧
    next.w.delay.toNat + next.w.low = 5 + 2 * pp + next.w.high
  v : next.v.low = 0 ∧ next.v.high = pp
  u : next.u.low = 1 ∧ next.u.high = 1 - pp
  p : next.p.low = pp ∧
    next.p.delay.toNat + next.p.low = 6 + next.p.high
  h : next.h.low = 0 ∧ next.h.high = 1
  g : next.g.low = 1 ∧ next.g.high = 1 ∧ next.g.delay.toNat = 0

theorem low_nine_next_ports
    (ww pp bRef : Nat) (label : NineLabels) (next : NineControl)
    (bounded : NineBounds (LowNineEscapeState ww pp bRef))
    (cell : NineCell (LowNineEscapeState ww pp bRef) label next) :
    NineCell (LowNineEscapeState ww pp bRef) label next ∧
    LowNineNextPortsAt ww pp next := by
  obtain ⟨_, bZero, hNine, gNine, eZero, pWord, uWord, vWord, wWord, _⟩ :=
    low_nine_escape_step ww pp bRef label next bounded cell
  have wBit : ww ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.1.2.2.1
  have pBit : pp ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.2.2.2.1.2.2.1
  obtain ⟨wb, wr, wq, wl, wd, we⟩ := grow_data _ _ _ _ cell.w rfl
  obtain ⟨vb, vr, vq, vl, ve⟩ := flat_data _ _ _ _ cell.v rfl
  obtain ⟨ub, ur, uq, ul, ue⟩ := flat_data _ _ _ _ cell.u rfl
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ := grow_data _ _ _ _ cell.p rfl
  obtain ⟨hb, hr, hq, hl, he⟩ := flat_data _ _ _ _ cell.h rfl
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ := grow_data _ _ _ _ cell.g rfl
  simp [LowNineEscapeState] at wq wl wd we vq vl ve uq ul ue
    pq pl pd pe hq hl he gq gl gd ge
  refine ⟨cell, ⟨?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow cell.w.1.2.2.2.2
  · simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow cell.v.1.2.2.2.2
  · simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow cell.u.1.2.2.2.2
  · simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow cell.p.1.2.2.2.2
  · simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow cell.h.1.2.2.2.2
  · simpa [nextState, LowNineEscapeState] using
      congrArg State.overflow cell.g.1.2.2.2.2

/-- Three consecutive genuine older columns at an arbitrary starting index.
No terminal projection is substituted for these actual full-row cells. -/
structure NineBalanceInverseAt
    (i : Nat) (wq zq yq xq rq : Nat → Nat)
    (zs ys xs rs : Nat → State) : Prop where
  cells : ∀ a, a = i ∨ a = i + 1 ∨ a = i + 2 →
    OriginalCell (rs a) (rq a) (rs (a + 1)) (xq a) ∧
    OriginalCell (xs a) (xq a) (xs (a + 1)) (yq a) ∧
    OriginalCell (ys a) (yq a) (ys (a + 1)) (zq a) ∧
    OriginalCell (zs a) (zq a) (zs (a + 1)) (wq a)
  modes : (rs i).overflow = 1 ∧ (xs i).overflow = 0 ∧
    (ys i).overflow = 0 ∧ (zs i).overflow = 0
  z_ports : (zs i).low = 0 ∧ (zs i).high = 0
  y_ports : (ys i).low = 1 ∧ (ys i).high = 1
  x_ports : (xs i).low = 1 ∧ (xs i).high = 1
  r_bits : (rs i).low ≤ 1 ∧ (rs i).high ≤ 1
  r_balance : (rs i).delay.toNat + (rs i).low = 9 + (rs i).high

/-- The full forward escape and its next cell contradict all four actual W/P
cut modes after coupling the SAME three older columns. The final neutral9
has current ordinary1/reflected0 and next reflected0; the following X9 has
current ordinary0/reflected0 and next reflected0. Y18 retains both next bits. -/
theorem low_nine_nine_balance_impossible
    (i ww pp bRef : Nat) (label following : NineLabels)
    (next after : NineControl)
    (bounded : NineBounds (LowNineEscapeState ww pp bRef))
    (cell : NineCell (LowNineEscapeState ww pp bRef) label next)
    (nextCell : NineCell next following after)
    (wq zq yq xq rq : Nat → Nat) (zs ys xs rs : Nat → State)
    (inverse : NineBalanceInverseAt i wq zq yq xq rq zs ys xs rs)
    (matching : wq i = label.w) (matchingNext : wq (i + 1) = following.w) :
    False := by
  obtain ⟨_, _, _, _, _, _, _, _, wWord, _⟩ :=
    low_nine_escape_step ww pp bRef label next bounded cell
  have ports := (low_nine_next_ports ww pp bRef label next bounded cell).2
  have wBit : ww ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.1.2.2.1
  have pBit : pp ≤ 1 := by
    simpa [LowNineEscapeState] using bounded.2.2.2.1.2.2.1
  obtain ⟨r0, x0, y0, z0⟩ := inverse.cells i (Or.inl rfl)
  obtain ⟨r1, x1, y1, z1⟩ := inverse.cells (i + 1) (Or.inr (Or.inl rfl))
  obtain ⟨r2, x2, y2, z2⟩ := inverse.cells (i + 2) (Or.inr (Or.inr rfl))
  have rm1 : (rs (i + 1)).overflow = 1 := by
    simpa only [nextState, inverse.modes.1] using
      congrArg State.overflow r0.1.2.2.2.2
  have xm1 : (xs (i + 1)).overflow = 0 := by
    simpa only [nextState, inverse.modes.2.1] using
      congrArg State.overflow x0.1.2.2.2.2
  have ym1 : (ys (i + 1)).overflow = 0 := by
    simpa only [nextState, inverse.modes.2.2.1] using
      congrArg State.overflow y0.1.2.2.2.2
  have zm1 : (zs (i + 1)).overflow = 0 := by
    simpa only [nextState, inverse.modes.2.2.2] using
      congrArg State.overflow z0.1.2.2.2.2
  have rm2 : (rs (i + 2)).overflow = 1 := by
    simpa only [nextState, rm1] using congrArg State.overflow r1.1.2.2.2.2
  have xm2 : (xs (i + 2)).overflow = 0 := by
    simpa only [nextState, xm1] using congrArg State.overflow x1.1.2.2.2.2
  have ym2 : (ys (i + 2)).overflow = 0 := by
    simpa only [nextState, ym1] using congrArg State.overflow y1.1.2.2.2.2
  have zm2 : (zs (i + 2)).overflow = 0 := by
    simpa only [nextState, zm1] using congrArg State.overflow z1.1.2.2.2.2
  obtain ⟨r0b, r0r, r0q, r0l, r0d, r0e⟩ := grow_data _ _ _ _ r0 inverse.modes.1
  obtain ⟨x0b, x0r, x0q, x0l, x0e⟩ := flat_data _ _ _ _ x0 inverse.modes.2.1
  obtain ⟨y0b, y0r, y0q, y0l, y0e⟩ := flat_data _ _ _ _ y0 inverse.modes.2.2.1
  obtain ⟨z0b, z0r, z0q, z0l, z0e⟩ := flat_data _ _ _ _ z0 inverse.modes.2.2.2
  obtain ⟨r1b, r1r, r1q, r1l, r1d, r1e⟩ := grow_data _ _ _ _ r1 rm1
  obtain ⟨x1b, x1r, x1q, x1l, x1e⟩ := flat_data _ _ _ _ x1 xm1
  obtain ⟨y1b, y1r, y1q, y1l, y1e⟩ := flat_data _ _ _ _ y1 ym1
  obtain ⟨z1b, z1r, z1q, z1l, z1e⟩ := flat_data _ _ _ _ z1 zm1
  obtain ⟨r2b, r2r, r2q, r2l, r2d, r2e⟩ := grow_data _ _ _ _ r2 rm2
  obtain ⟨x2b, x2r, x2q, x2l, x2e⟩ := flat_data _ _ _ _ x2 xm2
  obtain ⟨y2b, y2r, y2q, y2l, y2e⟩ := flat_data _ _ _ _ y2 ym2
  obtain ⟨z2b, z2r, z2q, z2l, z2e⟩ := flat_data _ _ _ _ z2 zm2
  obtain ⟨fw, fv, fu, fp, fh, fg⟩ := ports.modes
  obtain ⟨w1b, w1r, w1q, w1l, w1d, w1e⟩ := grow_data _ _ _ _ nextCell.w fw
  obtain ⟨v1b, v1r, v1q, v1l, v1e⟩ := flat_data _ _ _ _ nextCell.v fv
  obtain ⟨u1b, u1r, u1q, u1l, u1e⟩ := flat_data _ _ _ _ nextCell.u fu
  obtain ⟨p1b, p1r, p1q, p1l, p1d, p1e⟩ := grow_data _ _ _ _ nextCell.p fp
  obtain ⟨h1b, h1r, h1q, h1l, h1e⟩ := flat_data _ _ _ _ nextCell.h fh
  obtain ⟨g1b, g1r, g1q, g1l, g1d, g1e⟩ := grow_data _ _ _ _ nextCell.g fg
  have zPorts := inverse.z_ports
  have yPorts := inverse.y_ports
  have xPorts := inverse.x_ports
  have rBits := inverse.r_bits
  have rBalance := inverse.r_balance
  have wPorts := ports.w
  have vPorts := ports.v
  have uPorts := ports.u
  have pPorts := ports.p
  have hPorts := ports.h
  have gPorts := ports.g
  have r1LowBit : (rs (i + 1)).low ≤ 1 := by omega
  have digit1 := Nat.mod_lt (rq (i + 1) + (rs (i + 1)).low)
    (show 0 < 10 by decide)
  have wCases : ww = 0 ∨ ww = 1 := by omega
  have pCases : pp = 0 ∨ pp = 1 := by omega
  rcases wCases with wZero | wOne
  · rcases pCases with pZero | pOne
    · have first :
          xq i = 14 ∧ yq i = 10 ∧ zq i = 2 ∧
          (xs (i + 1)).low = 1 ∧ (xs (i + 1)).high = 1 ∧
          (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = 1 ∧
          (zs (i + 1)).low = 0 ∧ (zs (i + 1)).high = 1 ∧
          (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
            5 + (rs (i + 1)).high := by omega
      have xUpper : xq (i + 1) ≤ 15 := by omega
      have yUpper : yq (i + 1) ≤ 12 := by omega
      have zUpper : zq (i + 1) ≤ 6 := by omega
      omega
    · have first :
          xq i = 15 ∧ yq i = 11 ∧ zq i = 3 ∧
          (xs (i + 1)).low = 1 ∧ (xs (i + 1)).high = 0 ∧
          (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = 0 ∧
          (zs (i + 1)).low = 0 ∧ (zs (i + 1)).high = 1 ∧
          (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
            6 + (rs (i + 1)).high := by omega
      have xLower : 5 ≤ xq (i + 1) := by omega
      have neutral :
          xq (i + 1) = 9 ∧ yq (i + 1) = 9 ∧ zq (i + 1) = 9 ∧
          wq (i + 1) = 9 := by omega
      have vLower : 16 ≤ following.v := by omega
      have uLower : 12 ≤ following.u := by omega
      omega
  · rcases pCases with pZero | pOne
    · have first :
          xq i = 16 ∧ yq i = 13 ∧ zq i = 7 ∧
          (xs (i + 1)).low = 1 ∧ (xs (i + 1)).high = 0 ∧
          (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = 0 ∧
          (zs (i + 1)).low = 0 ∧ (zs (i + 1)).high = 0 ∧
          (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
            7 + (rs (i + 1)).high := by omega
      have xLower : 6 ≤ xq (i + 1) := by omega
      have neutral :
          xq (i + 1) = 9 ∧ yq (i + 1) = 9 ∧ zq (i + 1) = 9 ∧
          wq (i + 1) = 18 := by omega
      have vFourteen : following.v = 14 := by omega
      omega
    · have first :
          xq i = 16 ∧ yq i = 13 ∧ zq i = 8 ∧
          (xs (i + 1)).low = 1 ∧ (xs (i + 1)).high = 0 ∧
          (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = 1 ∧
          (zs (i + 1)).low = 0 ∧ (zs (i + 1)).high = 0 ∧
          (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
            7 + (rs (i + 1)).high := by omega
      have xLower : 6 ≤ xq (i + 1) := by omega
      have wLower : 2 ≤ following.w := by omega
      have wNotEighteen : following.w ≠ 18 := by
        intro eighteen
        have vSixteen : following.v = 16 := by omega
        have uLower : 12 ≤ following.u := by omega
        omega
      have xSix : xq (i + 1) = 6 := by omega
      have yThirteen : yq (i + 1) = 13 := by omega
      have zModes : zq (i + 1) = 7 ∨ zq (i + 1) = 8 := by omega
      have wRange : 14 ≤ following.w ∧ following.w ≤ 17 := by omega
      have wNotFifteen : following.w ≠ 15 := by
        intro fifteen
        have vThirteen : following.v = 13 := by omega
        have uRange : 6 ≤ following.u ∧ following.u ≤ 7 := by omega
        have pRange : 13 ≤ following.p ∧ following.p ≤ 16 := by omega
        have hRange : 10 ≤ following.h ∧ following.h ≤ 13 := by omega
        have gUpper : following.g ≤ 7 := by omega
        omega
      have wNotSeventeen : following.w ≠ 17 := by
        intro seventeen
        have vFifteen : following.v = 15 := by omega
        have uLower : 10 ≤ following.u := by omega
        omega
      have nextZZero : (zs (i + 2)).high = 0 := by omega
      have trueNeutral :
          rq (i + 1) = 9 ∧ (rs (i + 1)).low = 1 ∧
          (rs (i + 1)).high = 0 ∧ (rs (i + 2)).low = 1 ∧
          (rs (i + 2)).high = 0 ∧ (rs (i + 2)).delay.toNat = 9 := by omega
      have nextXPorts :
          (xs (i + 2)).low = 0 ∧ (xs (i + 2)).high = 0 := by omega
      have nextYLow : (ys (i + 2)).low = 1 := by omega
      have xNextNine : xq (i + 2) = 9 := by omega
      have xNextReflected : (xs (i + 3)).high = 0 := by omega
      have yNextEighteen : yq (i + 2) = 18 := by omega
      have zNextLower : 17 ≤ zq (i + 2) := by omega
      omega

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

/-- The whole SAME parent is retained. Intrinsic R≥46 and J=R+1 supply the
two interior nine-cells and all older columns11/12/13 in either true parity.
This removes the H9 exit, not the E9, G0/H10 or G9/H14 siblings. -/
theorem same_zero_mode_low_nine_excluded
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧
    (gRef = 1 → columnSum h U 10 ≠ 9) := by
  refine ⟨given, ?_⟩
  intro gOne hNine
  let words := witnessWords L W U K J d e g h p u v w
  let states := controlAt J words
  let labels := labelsAt words
  let flags := flagsAt words
  have exit := given.retained
  have raw := exit.retained
  have trace : ResidualTrace (J / 2) parity states labels flags :=
    exit.supplied_exit.relative.trace
  obtain ⟨entry, strict, bZero, xFourteen, rChoice, xLow,
      rBalance, hNext, gNext, eNext, pNext, uNext, vNext, wNext, wLower⟩ :=
    given.h9 gOne hNine
  obtain ⟨zTen, yTen, xChoice, zLow, zHigh, yLow, yHigh, xHigh⟩ :=
    exit.one_inverse gOne
  have profiles : AliasOneExitBranches (states 10).g.high (labels 10) :=
    exit.one_profiles gOne
  have hSelected : (labels 10).h = 9 := hNine
  have wTen : columnSum w J 10 = 1 := by
    change (labels 10).w = 1
    rcases profiles with nine | zero | low | high <;> omega
  have rRoom := raw.room
  have widths := raw.width
  have inside : 12 < J / 2 := by omega
  have bounded : NineBounds
      (LowNineEscapeState (states 11).w.high (states 11).p.high
        (states 8).b.high) := by
    simpa only [entry] using trace.bounded 11 (by decide) (by omega)
  have first : NineCell
      (LowNineEscapeState (states 11).w.high (states 11).p.high
        (states 8).b.high) (labels 11) (states 12) := by
    simpa only [entry] using (trace.steps 11 (by decide) (by omega)).1
  have second := (trace.steps 12 (by decide) inside).1
  have inverse : NineBalanceInverseAt 11
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R)) := by
    refine
      { cells := ?_
        modes := ⟨raw.r_ending, raw.x_ending, raw.y_ending, raw.incoming.ending⟩
        z_ports := ⟨zLow, ?_⟩
        y_ports := ⟨yLow, yHigh⟩
        x_ports := ⟨xLow, xHigh⟩
        r_bits := ⟨raw.r_map.carry_bounds 11 (by omega),
          raw.r_map.carry_bounds (R - 11) (by omega)⟩
        r_balance := rBalance }
    · intro a selected
      have sourceRoom : a < R := by
        rcases selected with firstIndex | secondIndex | thirdIndex <;> omega
      have targetRoom : a < J := by omega
      exact
        ⟨same_actual_map_cell (orbit 196 (t - 13)) R J r x
            raw.r_canonical raw.r_map a sourceRoom targetRoom,
         same_actual_map_cell (orbit 196 (t - 12)) J J x y
            raw.x_canonical raw.x_map a targetRoom targetRoom,
         same_actual_map_cell (orbit 196 (t - 11)) J J y z
            raw.y_canonical raw.y_map a targetRoom targetRoom,
         same_actual_map_cell (orbit 196 (t - 10)) J J z w
            raw.incoming.canonical raw.incoming.same_digits a targetRoom targetRoom⟩
    · change carry (columnSum z J) (J - 11) = 0
      omega
  exact low_nine_nine_balance_impossible
    11 (states 11).w.high (states 11).p.high (states 8).b.high
    (labels 11) (labels 12) (states 12) (states 13)
    bounded first second
    (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
    (columnSum r R)
    (actualState J (columnSum z J)) (actualState J (columnSum y J))
    (actualState J (columnSum x J)) (actualState R (columnSum r R))
    inverse rfl rfl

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

/-- The same original27 tuple and whole callback remain first. Only the H9
alternative is excluded; no selector or full G_K4 contradiction is inferred. -/
theorem actual_original16_low_nine_excluded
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
                (gRef = 1 → columnSum h U 10 ≠ 9)) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_low_nine_inverse
        t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
        h p U K history terminal third previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit, lowNine⟩ := branches parity alias
  have excluded := same_zero_mode_low_nine_excluded t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef lowNine
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit, excluded.1, excluded.2⟩

end Direct196Nongrowth.KFourAliasLowNineEscapeExclusion
