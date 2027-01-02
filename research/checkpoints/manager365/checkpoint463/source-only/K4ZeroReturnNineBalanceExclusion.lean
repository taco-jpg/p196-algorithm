import P196.Direct196Nongrowth.KFourZeroReflectedNineExclusion

/-!
The surviving zero-reflected return is coupled to the SAME older inverse.
The corrected R transition has balance9, with both R9 andR18 aliases.
No state equality with the separate H9 lane is asserted. The original
actual clocks, widths and both true terminal parities are retained.
SOURCE_ONLY_UNCOMPILED; no enumeration, search, native or parent replay.
-/
namespace Direct196Nongrowth.KFourZeroReturnNineBalanceExclusion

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

open Direct196Nongrowth.KFourZeroReflectedNineExclusion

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

structure ZeroReturnInverseAt
    (i : Nat) (wq zq yq xq rq : Nat → Nat)
    (zs ys xs rs : Nat → State) : Prop where
  cells : ∀ a, i ≤ a → a ≤ i + 2 →
    OriginalCell (rs a) (rq a) (rs (a + 1)) (xq a) ∧
    OriginalCell (xs a) (xq a) (xs (a + 1)) (yq a) ∧
    OriginalCell (ys a) (yq a) (ys (a + 1)) (zq a) ∧
    OriginalCell (zs a) (zq a) (zs (a + 1)) (wq a)
  modes : ∀ a, i ≤ a → a ≤ i + 2 →
    (rs a).overflow = 1 ∧ (xs a).overflow = 0 ∧
    (ys a).overflow = 0 ∧ (zs a).overflow = 0
  z_ports : (zs i).low = 1 ∧ (zs i).high = 1
  y_ports : (ys i).low = 1 ∧ (ys i).high = 0
  x_ports : (xs i).low = 0 ∧ (xs i).high = 1
  r_bits : (rs i).low ≤ 1 ∧ (rs i).high ≤ 1
  r_balance : (rs i).delay.toNat + (rs i).low = 5 + (rs i).high

theorem four_balance_thirteen_next
    (s next : State) (q : Nat)
    (cell : OriginalCell s q next 13) (growing : s.overflow = 1)
    (lowBit : s.low ≤ 1) (highBit : s.high ≤ 1)
    (balance : s.delay.toNat + s.low = 4 + s.high) :
    OriginalCell s q next 13 ∧
    next.delay.toNat + next.low = 9 + next.high ∧
    ((q = 9 ∧ s.low = 0 ∧ s.high = 0 ∧
        next.low = 0 ∧ next.high = 0 ∧ next.delay.toNat = 9) ∨
     (q = 18 ∧ s.high = 1 ∧ next.low = 1 ∧
        next.delay.toNat = 8 + next.high)) := by
  obtain ⟨bound, reflected, quotient, ordinary, delayed, emitted⟩ :=
    grow_data _ _ _ _ cell growing
  have modes : q = 9 ∨ q = 18 := by omega
  refine ⟨cell, ?_, ?_⟩
  · omega
  · rcases modes with nine | eighteen
    · exact Or.inl ⟨nine, by omega, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨eighteen, by omega, by omega, by omega⟩

theorem nine_balance_mirror_forces_nine
    (r x y z rn xn yn zn : State) (rq xq yq zq wq : Nat)
    (rCell : OriginalCell r rq rn xq)
    (xCell : OriginalCell x xq xn yq)
    (yCell : OriginalCell y yq yn zq)
    (zCell : OriginalCell z zq zn wq)
    (modes : r.overflow = 1 ∧ x.overflow = 0 ∧
      y.overflow = 0 ∧ z.overflow = 0)
    (rBits : r.low ≤ 1 ∧ r.high ≤ 1)
    (balance : r.delay.toNat + r.low = 9 + r.high)
    (xPorts : x.low = 1 ∧ x.high = 0)
    (yPorts : y.low = 0 ∧ y.high = 1)
    (zPorts : z.low = 1 ∧ z.high = 0) :
    xq = 9 ∧ yq = 9 ∧ zq = 9 ∧ wq = 9 ∧
    xn.low = 1 ∧ xn.high = 0 ∧ yn.low = 0 ∧ yn.high = 1 ∧
    zn.low = 1 ∧ zn.high = 0 ∧
    rn.delay.toNat + rn.low = rn.high ∧
    ((rq = 0 ∧ r.high = 0 ∧ rn.low = 0 ∧ rn.delay.toNat = rn.high) ∨
     (rq = 9 ∧ r.low = 1 ∧ r.high = 1 ∧
       rn.low = 1 ∧ rn.high = 1 ∧ rn.delay.toNat = 0)) := by
  obtain ⟨rb, rr, rquot, rl, rd, re⟩ := grow_data _ _ _ _ rCell modes.1
  obtain ⟨xb, xr, xquot, xl, xe⟩ := flat_data _ _ _ _ xCell modes.2.1
  obtain ⟨yb, yr, yquot, yl, ye⟩ := flat_data _ _ _ _ yCell modes.2.2.1
  obtain ⟨zb, zr, zquot, zl, ze⟩ := flat_data _ _ _ _ zCell modes.2.2.2
  have xRange : 8 ≤ xq ∧ xq ≤ 9 := by omega
  have xNine : xq = 9 := by
    by_contra failure
    have xEight : xq = 8 := by omega
    have yLower : 17 ≤ yq := by omega
    have zLower : 14 ≤ zq := by omega
    omega
  have yNine : yq = 9 := by omega
  have zNine : zq = 9 := by omega
  have wNine : wq = 9 := by omega
  have rModes : rq = 0 ∨ rq = 9 := by omega
  refine ⟨xNine, yNine, zNine, wNine,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_⟩
  rcases rModes with zero | nine
  · exact Or.inl ⟨zero, by omega, by omega, by omega⟩
  · exact Or.inr ⟨nine, by omega, by omega, by omega, by omega, by omega⟩


structure ZeroReturnInverseRestrictionAt
    (i : Nat) (wq zq yq xq rq : Nat → Nat)
    (zs ys xs rs : Nat → State) : Prop where
  retained : ZeroReturnInverseAt i wq zq yq xq rq zs ys xs rs
  first_x : xq i = 9
  second_x : xq (i + 1) = 13
  r_alternatives :
    ((rq (i + 1) = 9 ∧ (rs (i + 1)).low = 0 ∧
        (rs (i + 1)).high = 0 ∧ (rs (i + 2)).low = 0 ∧
        (rs (i + 2)).high = 0 ∧ (rs (i + 2)).delay.toNat = 9) ∨
     (rq (i + 1) = 18 ∧ (rs (i + 1)).high = 1 ∧
        (rs (i + 2)).low = 1 ∧
        (rs (i + 2)).delay.toNat = 8 + (rs (i + 2)).high))
  mirror_balance :
    (rs (i + 2)).delay.toNat + (rs (i + 2)).low =
      9 + (rs (i + 2)).high
  mirror_ports :
    (xs (i + 2)).low = 1 ∧ (xs (i + 2)).high = 0 ∧
    (ys (i + 2)).low = 0 ∧ (ys (i + 2)).high = 1 ∧
    (zs (i + 2)).low = 1 ∧ (zs (i + 2)).high = 0
  third_columns :
    xq (i + 2) = 9 ∧ yq (i + 2) = 9 ∧ zq (i + 2) = 9 ∧ wq (i + 2) = 9
  third_ports :
    (xs (i + 3)).low = 1 ∧ (xs (i + 3)).high = 0 ∧
    (ys (i + 3)).low = 0 ∧ (ys (i + 3)).high = 1 ∧
    (zs (i + 3)).low = 1 ∧ (zs (i + 3)).high = 0

theorem zero_return_inverse_restriction
    (i : Nat) (wq zq yq xq rq : Nat → Nat)
    (zs ys xs rs : Nat → State)
    (inverse : ZeroReturnInverseAt i wq zq yq xq rq zs ys xs rs)
    (firstWord : wq i = 0) (secondWord : wq (i + 1) = 9) :
    ZeroReturnInverseRestrictionAt i wq zq yq xq rq zs ys xs rs := by
  obtain ⟨r0, x0, y0, z0⟩ := inverse.cells i (by omega) (by omega)
  obtain ⟨r1, x1, y1, z1⟩ := inverse.cells (i + 1) (by omega) (by omega)
  obtain ⟨r2, x2, y2, z2⟩ := inverse.cells (i + 2) (by omega) (by omega)
  simp only [Nat.add_assoc] at r1 x1 y1 z1 r2 x2 y2 z2
  obtain ⟨rm0, xm0, ym0, zm0⟩ := inverse.modes i (by omega) (by omega)
  obtain ⟨rm1, xm1, ym1, zm1⟩ := inverse.modes (i + 1) (by omega) (by omega)
  obtain ⟨rm2, xm2, ym2, zm2⟩ := inverse.modes (i + 2) (by omega) (by omega)
  obtain ⟨r0b, r0r, r0q, r0l, r0d, r0e⟩ := grow_data _ _ _ _ r0 rm0
  obtain ⟨x0b, x0r, x0q, x0l, x0e⟩ := flat_data _ _ _ _ x0 xm0
  obtain ⟨y0b, y0r, y0q, y0l, y0e⟩ := flat_data _ _ _ _ y0 ym0
  obtain ⟨z0b, z0r, z0q, z0l, z0e⟩ := flat_data _ _ _ _ z0 zm0
  obtain ⟨r1b, r1r, r1q, r1l, r1d, r1e⟩ := grow_data _ _ _ _ r1 rm1
  obtain ⟨x1b, x1r, x1q, x1l, x1e⟩ := flat_data _ _ _ _ x1 xm1
  obtain ⟨y1b, y1r, y1q, y1l, y1e⟩ := flat_data _ _ _ _ y1 ym1
  obtain ⟨z1b, z1r, z1q, z1l, z1e⟩ := flat_data _ _ _ _ z1 zm1
  obtain ⟨r2b, r2r, r2q, r2l, r2d, r2e⟩ := grow_data _ _ _ _ r2 rm2
  obtain ⟨x2b, x2r, x2q, x2l, x2e⟩ := flat_data _ _ _ _ x2 xm2
  obtain ⟨y2b, y2r, y2q, y2l, y2e⟩ := flat_data _ _ _ _ y2 ym2
  obtain ⟨z2b, z2r, z2q, z2l, z2e⟩ := flat_data _ _ _ _ z2 zm2
  have zp := inverse.z_ports
  have yp := inverse.y_ports
  have xp := inverse.x_ports
  have rb := inverse.r_bits
  have balance := inverse.r_balance
  have rOneLow : (rs (i + 1)).low ≤ 1 := by omega
  have rTwoLow : (rs (i + 2)).low ≤ 1 := by omega
  have firstModes : xq i = 9 ∨ xq i = 12 ∨ xq i = 14 := by omega
  have firstNine : xq i = 9 := by
    rcases firstModes with nine | twelve | fourteen
    · exact nine
    · have firstPorts :
          (xs (i + 1)).low = 1 ∧ (xs (i + 1)).high = 0 ∧
          (ys (i + 1)).low = 0 ∧ (ys (i + 1)).high = 0 ∧
          (zs (i + 1)).low = 1 ∧ (zs (i + 1)).high = 1 ∧
          (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
            7 + (rs (i + 1)).high := by omega
      have xThree : xq (i + 1) = 3 := by omega
      have xLower : 6 ≤ xq (i + 1) := by omega
      omega
    · have firstPorts :
          (xs (i + 1)).low = 1 ∧ (xs (i + 1)).high = 1 ∧
          (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = 0 ∧
          (zs (i + 1)).low = 1 ∧ (zs (i + 1)).high = 1 ∧
          (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
            9 + (rs (i + 1)).high := by omega
      have second :
          xq (i + 1) = 12 ∧ yq (i + 1) = 6 ∧ zq (i + 1) = 14 ∧
          (xs (i + 2)).low = 1 ∧ (xs (i + 2)).high = 1 ∧
          (ys (i + 2)).high = 1 ∧
          (rs (i + 2)).delay.toNat + (rs (i + 2)).low =
            3 + (rs (i + 2)).high := by omega
      have xUpper : xq (i + 2) ≤ 13 := by omega
      have yUpper : yq (i + 2) ≤ 8 := by omega
      omega
  have firstPorts :
      (xs (i + 1)).low = 0 ∧ (xs (i + 1)).high = 1 ∧
      (ys (i + 1)).low = 1 ∧ (ys (i + 1)).high = 0 ∧
      (zs (i + 1)).low = 1 ∧ (zs (i + 1)).high = 1 ∧
      (rs (i + 1)).delay.toNat + (rs (i + 1)).low =
        4 + (rs (i + 1)).high := by omega
  have second :
      xq (i + 1) = 13 ∧ yq (i + 1) = 6 ∧ zq (i + 1) = 14 ∧
      (xs (i + 2)).low = 1 ∧ (xs (i + 2)).high = 0 ∧
      (ys (i + 2)).low = 0 ∧ (ys (i + 2)).high = 1 ∧
      (zs (i + 2)).low = 1 ∧ (zs (i + 2)).high = 0 := by omega
  have rThirteen : OriginalCell (rs (i + 1)) (rq (i + 1))
      (rs (i + 2)) 13 := by
    simpa only [second.1] using r1
  obtain ⟨_, balanceNine, alternatives⟩ :=
    four_balance_thirteen_next _ _ _ rThirteen rm1 rOneLow r0r (by omega)
  have mirror := nine_balance_mirror_forces_nine
    (rs (i + 2)) (xs (i + 2)) (ys (i + 2)) (zs (i + 2))
    (rs (i + 3)) (xs (i + 3)) (ys (i + 3)) (zs (i + 3))
    (rq (i + 2)) (xq (i + 2)) (yq (i + 2)) (zq (i + 2)) (wq (i + 2))
    r2 x2 y2 z2 ⟨rm2, xm2, ym2, zm2⟩ ⟨rTwoLow, r1r⟩
    balanceNine ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩
  obtain ⟨xn, yn, zn, wn, xl, xh, yl, yh, zl, zh, _, _⟩ := mirror
  exact ⟨inverse, firstNine, second.1, alternatives, balanceNine,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨xn, yn, zn, wn⟩, ⟨xl, xh, yl, yh, zl, zh⟩⟩


structure ZeroReturnNextAt (pp : Nat) (s : NineControl) : Prop where
  modes : s.w.overflow = 1 ∧ s.v.overflow = 0 ∧ s.u.overflow = 0 ∧
    s.p.overflow = 1 ∧ s.h.overflow = 0 ∧ s.g.overflow = 1 ∧
    s.e.overflow = 0 ∧ s.a.overflow = 0 ∧ s.b.overflow = 0
  w : s.w.low ≤ pp ∧ s.w.high ≤ 1 ∧
    s.w.delay.toNat + s.w.low = 2 * pp + s.w.high
  v : s.v.low = 0 ∧ s.v.high = 1
  u : s.u.low = 1 ∧ s.u.high = pp
  p : s.p.low = pp ∧ s.p.high ≤ 1 ∧
    s.p.delay.toNat + s.p.low = 5 + s.p.high
  h : s.h.low = 0 ∧ s.h.high = 0
  g : s.g.low = 1 ∧ s.g.high ≤ 1 ∧ s.g.delay.toNat = 4 + s.g.high
  e : s.e.low = 1 ∧ s.e.high = 0
  a : s.a.low = 1 ∧ s.a.high = 0
  b : s.b.low = 1 ∧ s.b.high ≤ 1

structure ZeroReturnSecondAt (s : NineControl) : Prop where
  modes : s.w.overflow = 1 ∧ s.v.overflow = 0 ∧ s.u.overflow = 0 ∧
    s.p.overflow = 1 ∧ s.h.overflow = 0 ∧ s.g.overflow = 1 ∧
    s.e.overflow = 0 ∧ s.a.overflow = 0 ∧ s.b.overflow = 0
  w : s.w.low = 0 ∧ s.w.high = 1 ∧ s.w.delay.toNat = 0
  v : s.v.low = 1 ∧ s.v.high = 0
  u : s.u.low = 0 ∧ s.u.high = 0
  p : s.p.low = 0 ∧ s.p.high ≤ 1 ∧ s.p.delay.toNat = 1 + s.p.high
  h : s.h.low = 0 ∧ s.h.high = 1
  g : s.g.low = 1 ∧ s.g.high ≤ 1 ∧ s.g.delay.toNat = 3 + s.g.high
  e : s.e.low = 1 ∧ s.e.high = 0
  a : s.a.low = 1 ∧ s.a.high = 0
  b : s.b.low = 1 ∧ s.b.high ≤ 1

structure HighEightDelayAt (s : NineControl) : Prop where
  modes : s.p.overflow = 1 ∧ s.h.overflow = 0 ∧
    s.g.overflow = 1 ∧ s.e.overflow = 0 ∧ s.a.overflow = 0
  p : s.p.low = 1 ∧ s.p.high ≤ 1 ∧ s.p.delay.toNat = 8 + s.p.high
  h : s.h.low = 1 ∧ s.h.high = 0
  g : s.g.low = 0 ∧ s.g.delay.toNat = s.g.high
  e : s.e.low = 0 ∧ s.e.high = 0
  a : s.a.low = 1 ∧ s.a.high = 0


theorem one_reflected_zero_return_next
    (ww pp bRef : Nat) (label : NineLabels) (next : NineControl)
    (bounded : NineBounds (AliasNineState 0 0 ww pp 1 bRef))
    (cell : NineCell (AliasNineState 0 0 ww pp 1 bRef) label next) :
    NineCell (AliasNineState 0 0 ww pp 1 bRef) label next ∧
    pp ≤ 1 ∧ label.e = 9 ∧ label.h = 7 ∧ label.g = 14 ∧
    label.p = 5 + 9 * pp ∧ label.u = 12 + 4 * pp ∧
    label.v = 5 + 2 * pp ∧ label.w = 2 * pp + 9 * ww ∧ ww ≤ pp ∧
    ZeroReturnNextAt pp next := by
  have pair := (original_alias_nine_pair_modes 0 0 ww pp 1 bRef
    label next bounded cell).2
  have eNine : label.e = 9 := by
    rcases pair.e_modes with four | nine
    · have impossible := pair.four four
      omega
    · exact nine
  have nine := pair.nine eNine
  have common := pair.common
  have pBit : pp ≤ 1 := by
    simpa [AliasNineState] using bounded.2.2.2.1.2.2.1
  have wBit : ww ≤ 1 := by
    simpa [AliasNineState] using bounded.1.2.2.1
  obtain ⟨wb, wr, wq, wl, wd, we⟩ :=
    grow_data _ _ _ _ cell.w rfl
  obtain ⟨vb, vr, vq, vl, ve⟩ :=
    flat_data _ _ _ _ cell.v rfl
  obtain ⟨ub, ur, uq, ul, ue⟩ :=
    flat_data _ _ _ _ cell.u rfl
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ cell.p rfl
  obtain ⟨hb, hr, hq, hl, he⟩ :=
    flat_data _ _ _ _ cell.h rfl
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ :=
    grow_data _ _ _ _ cell.g rfl
  obtain ⟨eb, er, eq, el, ee⟩ :=
    flat_data _ _ _ _ cell.e rfl
  obtain ⟨ab, ar, aq, al, ae⟩ :=
    flat_data _ _ _ _ cell.a rfl
  obtain ⟨bb, br, bq, bl, be⟩ :=
    flat_data _ _ _ _ cell.b rfl
  simp [AliasNineState] at wq wl wd we vq vl ve uq ul ue pq pl pd pe
    hq hl he gq gl gd ge eq el ee aq al ae bq bl be
  have words :
      label.u = 12 + 4 * pp ∧ label.v = 5 + 2 * pp ∧
      label.w = 2 * pp + 9 * ww ∧ ww ≤ pp := by omega
  refine ⟨cell, pBit, eNine, by omega, by omega, by omega,
    words.1, words.2.1, words.2.2.1, words.2.2.2, ?_⟩
  refine ⟨?_, ⟨by omega, wr, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, pr, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, gr, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, br⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.w.1.2.2.2.2
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.v.1.2.2.2.2
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.u.1.2.2.2.2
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
  · simpa [nextState, AliasNineState] using
      congrArg State.overflow cell.b.1.2.2.2.2

theorem zero_return_high_p_impossible
    (s next : NineControl) (label : NineLabels)
    (ports : ZeroReturnNextAt 1 s)
    (cell : NineCell s label next) : False := by
  obtain ⟨wm, vm, um, pm, hm, gm, em, am, bm⟩ := ports.modes
  obtain ⟨wb, wr, wq, wl, wd, we⟩ :=
    grow_data _ _ _ _ cell.w wm
  obtain ⟨vb, vr, vq, vl, ve⟩ :=
    flat_data _ _ _ _ cell.v vm
  obtain ⟨ub, ur, uq, ul, ue⟩ :=
    flat_data _ _ _ _ cell.u um
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ cell.p pm
  obtain ⟨hb, hr, hq, hl, he⟩ :=
    flat_data _ _ _ _ cell.h hm
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ :=
    grow_data _ _ _ _ cell.g gm
  obtain ⟨eb, er, eq, el, ee⟩ :=
    flat_data _ _ _ _ cell.e em
  obtain ⟨ab, ar, aq, al, ae⟩ :=
    flat_data _ _ _ _ cell.a am
  obtain ⟨bb, br, bq, bl, be⟩ :=
    flat_data _ _ _ _ cell.b bm
  have wp := ports.w
  have vp := ports.v
  have up := ports.u
  have pp := ports.p
  have hp := ports.h
  have gp := ports.g
  have ep := ports.e
  have ap := ports.a
  have bp := ports.b
  have eModes : label.e = 4 ∨ label.e = 9 := by omega
  have alternatives :
      (label.e = 4 ∧ label.h = 4 ∧ label.p = 9) ∨
      (label.e = 9 ∧ label.h = 6 ∧ label.p = 1 + 9 * s.p.high) := by omega
  have uLower : 10 ≤ label.u := by omega
  have vLower : 15 ≤ label.v := by omega
  have delayUpper : s.w.delay.toNat ≤ 3 := by omega
  have digit := Nat.mod_lt (label.w + s.w.low) (show 0 < 10 by decide)
  have vUpper : label.v ≤ 12 := by omega
  omega


theorem zero_return_low_p_next
    (s next : NineControl) (label : NineLabels)
    (ports : ZeroReturnNextAt 0 s)
    (cell : NineCell s label next) :
    NineCell s label next ∧
    label.w = 9 ∧ label.v = 10 ∧ label.u = 0 ∧ label.p = 1 ∧
    label.h = 6 ∧ label.g = 13 ∧ label.e = 9 ∧
    ZeroReturnSecondAt next := by
  obtain ⟨wm, vm, um, pm, hm, gm, em, am, bm⟩ := ports.modes
  obtain ⟨wb, wr, wq, wl, wd, we⟩ :=
    grow_data _ _ _ _ cell.w wm
  obtain ⟨vb, vr, vq, vl, ve⟩ :=
    flat_data _ _ _ _ cell.v vm
  obtain ⟨ub, ur, uq, ul, ue⟩ :=
    flat_data _ _ _ _ cell.u um
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ cell.p pm
  obtain ⟨hb, hr, hq, hl, he⟩ :=
    flat_data _ _ _ _ cell.h hm
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ :=
    grow_data _ _ _ _ cell.g gm
  obtain ⟨eb, er, eq, el, ee⟩ :=
    flat_data _ _ _ _ cell.e em
  obtain ⟨ab, ar, aq, al, ae⟩ :=
    flat_data _ _ _ _ cell.a am
  obtain ⟨bb, br, bq, bl, be⟩ :=
    flat_data _ _ _ _ cell.b bm
  have wp := ports.w
  have vp := ports.v
  have up := ports.u
  have pp := ports.p
  have hp := ports.h
  have gp := ports.g
  have ep := ports.e
  have ap := ports.a
  have bp := ports.b
  have eModes : label.e = 4 ∨ label.e = 9 := by omega
  have selected :
      label.e = 9 ∧ label.h = 6 ∧ label.g = 13 ∧
      label.p = 1 + 9 * s.p.high := by omega
  have digit := Nat.mod_lt (label.w + s.w.low) (show 0 < 10 by decide)
  have vUpper : label.v ≤ 10 := by omega
  have words :
      label.w = 9 ∧ label.v = 10 ∧ label.u = 0 ∧ label.p = 1 ∧
      s.w.high = 1 ∧ s.p.high = 0 := by omega
  refine ⟨cell, words.1, words.2.1, words.2.2.1, words.2.2.2.1,
    selected.2.1, selected.2.2.1, selected.1, ?_⟩
  refine ⟨?_, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, pr, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, gr, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, br⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [nextState, wm] using
      congrArg State.overflow cell.w.1.2.2.2.2
  · simpa [nextState, vm] using
      congrArg State.overflow cell.v.1.2.2.2.2
  · simpa [nextState, um] using
      congrArg State.overflow cell.u.1.2.2.2.2
  · simpa [nextState, pm] using
      congrArg State.overflow cell.p.1.2.2.2.2
  · simpa [nextState, hm] using
      congrArg State.overflow cell.h.1.2.2.2.2
  · simpa [nextState, gm] using
      congrArg State.overflow cell.g.1.2.2.2.2
  · simpa [nextState, em] using
      congrArg State.overflow cell.e.1.2.2.2.2
  · simpa [nextState, am] using
      congrArg State.overflow cell.a.1.2.2.2.2
  · simpa [nextState, bm] using
      congrArg State.overflow cell.b.1.2.2.2.2

theorem zero_return_second_nine_next
    (s next : NineControl) (label : NineLabels)
    (ports : ZeroReturnSecondAt s)
    (cell : NineCell s label next) (wNine : label.w = 9) :
    NineCell s label next ∧
    label.v = 9 ∧ label.u = 9 ∧ label.p = 18 ∧
    label.h = 10 ∧ label.g = 0 ∧ label.e = 4 ∧
    HighEightDelayAt next := by
  obtain ⟨wm, vm, um, pm, hm, gm, em, am, bm⟩ := ports.modes
  obtain ⟨wb, wr, wq, wl, wd, we⟩ :=
    grow_data _ _ _ _ cell.w wm
  obtain ⟨vb, vr, vq, vl, ve⟩ :=
    flat_data _ _ _ _ cell.v vm
  obtain ⟨ub, ur, uq, ul, ue⟩ :=
    flat_data _ _ _ _ cell.u um
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ cell.p pm
  obtain ⟨hb, hr, hq, hl, he⟩ :=
    flat_data _ _ _ _ cell.h hm
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ :=
    grow_data _ _ _ _ cell.g gm
  obtain ⟨eb, er, eq, el, ee⟩ :=
    flat_data _ _ _ _ cell.e em
  obtain ⟨ab, ar, aq, al, ae⟩ :=
    flat_data _ _ _ _ cell.a am
  obtain ⟨bb, br, bq, bl, be⟩ :=
    flat_data _ _ _ _ cell.b bm
  have wp := ports.w
  have vp := ports.v
  have up := ports.u
  have pp := ports.p
  have hp := ports.h
  have gp := ports.g
  have ep := ports.e
  have ap := ports.a
  have bp := ports.b
  have vNine : label.v = 9 := by omega
  have uNine : label.u = 9 := by omega
  have pEighteen : label.p = 18 := by omega
  have hTen : label.h = 10 := by omega
  have gSmall : label.g = 0 ∨ label.g = 1 := by omega
  have eModes : label.e = 4 ∨ label.e = 5 := by omega
  have eFour : label.e = 4 := by
    by_contra failure
    have eFive : label.e = 5 := by omega
    have aLower : 11 ≤ label.a := by omega
    omega
  have gZero : label.g = 0 := by omega
  refine ⟨cell, vNine, uNine, pEighteen, hTen, gZero, eFour, ?_⟩
  refine ⟨?_, ⟨by omega, pr, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [nextState, pm] using congrArg State.overflow cell.p.1.2.2.2.2
  · simpa [nextState, hm] using congrArg State.overflow cell.h.1.2.2.2.2
  · simpa [nextState, gm] using congrArg State.overflow cell.g.1.2.2.2.2
  · simpa [nextState, em] using congrArg State.overflow cell.e.1.2.2.2.2
  · simpa [nextState, am] using congrArg State.overflow cell.a.1.2.2.2.2


private theorem high_eight_tail_impossible
    (s next : NineControl) (label : NineLabels)
    (ports : HighEightDelayAt s) (lower : 8 ≤ label.h)
    (hCell : OriginalCell s.h label.h next.h label.g)
    (gCell : OriginalCell s.g label.g next.g label.e)
    (eCell : OriginalCell s.e label.e next.e label.a)
    (aCell : OriginalCell s.a label.a next.a label.b) : False := by
  obtain ⟨pm, hm, gm, em, am⟩ := ports.modes
  obtain ⟨hb, hr, hq, hl, he⟩ := flat_data _ _ _ _ hCell hm
  obtain ⟨gb, gr, gq, gl, gd, ge⟩ := grow_data _ _ _ _ gCell gm
  obtain ⟨eb, er, eqn, el, ee⟩ := flat_data _ _ _ _ eCell em
  obtain ⟨ab, ar, aq, al, ae⟩ := flat_data _ _ _ _ aCell am
  have hp := ports.h
  have gp := ports.g
  have ep := ports.e
  have ap := ports.a
  have hModes : label.h = 8 ∨ label.h = 9 := by omega
  rcases hModes with eight | nine
  · have gModes : label.g = 17 ∨ label.g = 18 := by omega
    have trueCurrent : s.g.high = 1 := by omega
    have eModes : label.e = 8 ∨ label.e = 9 := by omega
    have aLower : 16 ≤ label.a := by omega
    omega
  · have trueNext : next.h.high = 0 := by omega
    have gNine : label.g = 9 := by omega
    have eLower : 9 ≤ label.e := by omega
    have eNine : label.e = 9 := by omega
    have aEighteen : label.a = 18 := by omega
    omega

theorem high_eight_cell_impossible
    (s next : NineControl) (label : NineLabels)
    (ports : HighEightDelayAt s) (cell : NineCell s label next) : False := by
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ cell.p ports.modes.1
  have pPorts := ports.p
  have lower : 8 ≤ label.h := by omega
  exact high_eight_tail_impossible s next label ports lower
    cell.h cell.g cell.e cell.a

theorem high_eight_even_impossible
    (s next : NineControl) (label : NineLabels) (center : LastFour)
    (before after : HighFlags) (ports : HighEightDelayAt s)
    (block : EvenCenterBlock s next label center before after) : False := by
  have pGrowing := ports.modes.1
  have pPorts := ports.p
  have extra := block.p_end.2.1
  simp [terminalExtra, pGrowing, pPorts.1, pPorts.2.2] at extra
  have lower : 8 ≤ label.h := by omega
  exact high_eight_tail_impossible s next label ports lower
    block.pair_h block.pair_g block.pair_e block.pair_a

theorem high_eight_odd_impossible
    (s next lastState : NineControl) (label : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (ports : HighEightDelayAt s)
    (block : OddCenterBlock s next lastState label
      hCenter gCenter last before after) : False := by
  obtain ⟨pb, pr, pq, pl, pd, pe⟩ :=
    grow_data _ _ _ _ block.pair_p ports.modes.1
  have pPorts := ports.p
  have lower : 8 ≤ label.h := by omega
  exact high_eight_tail_impossible s next label ports lower
    block.pair_h block.pair_g block.pair_e block.pair_a


open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourJointPhaseElevenTransport
open Direct196Nongrowth.KFourCompletedWJointResidues
open Direct196Nongrowth.KFourCompletedWOddSuffix
open Direct196Nongrowth.KFourCompletedWBoundaryDefect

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

theorem same_zero_return_excluded
    (t L W U K J R : Nat) (d e g h p u v w z y x r s : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) (pRef gRef : Nat)
    (given : LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef) :
    LowNineActualRestrictionAt t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef ∧ gRef = 1 := by
  refine ⟨given, ?_⟩
  have raw := given.retained.retained
  have gBit := raw.control_bits.2
  by_contra failure
  have gZero : gRef = 0 := by omega
  let words := witnessWords L W U K J d e g h p u v w
  let states := controlAt J words
  let labels := labelsAt words
  let flags := flagsAt words
  have relative := given.retained.supplied_exit.relative
  have trace : ResidualTrace (J / 2) parity states labels flags := relative.trace
  have actualPZero : (states 9).p.high = 0 := by
    rw [← raw.p_actual]
    exact given.retained.p_zero
  have actualGZero : (states 9).g.high = 0 := by
    rw [← raw.g_actual]
    exact gZero
  have nextGOne : (states 10).g.high = 1 :=
    (same_zero_mode_zero_reflected_nine_excluded t L W U K J R
      d e g h p u v w z y x r s parity bits pRef gRef given).2 gZero
  have cellTen := relative.cell
  have boundedTen := relative.modes.bounded
  rw [actualPZero, actualGZero, nextGOne] at cellTen boundedTen
  obtain ⟨_, pBit, eNine, hSeven, gFourteen, pWord, uWord,
    vWord, wWord, wLe, portsEleven⟩ :=
    one_reflected_zero_return_next (states 10).w.high (states 10).p.high
      (states 8).b.high (labels 10) (states 11) boundedTen cellTen
  have sourceRoom := raw.room
  have widths := raw.width
  have interiorRoom : 13 < J / 2 := by omega
  have cellEleven : NineCell (states 11) (labels 11) (states 12) :=
    (trace.steps 11 (by decide) (by omega)).1
  have cellTwelve : NineCell (states 12) (labels 12) (states 13) :=
    (trace.steps 12 (by decide) (by omega)).1
  have cellThirteen : NineCell (states 13) (labels 13) (states 14) :=
    (trace.steps 13 (by decide) interiorRoom).1
  have pZero : (states 10).p.high = 0 := by
    by_contra notZero
    have pOne : (states 10).p.high = 1 := by omega
    have portsOne : ZeroReturnNextAt 1 (states 11) := by
      simpa only [pOne] using portsEleven
    exact zero_return_high_p_impossible _ _ _ portsOne cellEleven
  have wFirst : columnSum w J 10 = 0 := by
    change (labels 10).w = 0
    omega
  have portsZero : ZeroReturnNextAt 0 (states 11) := by
    simpa only [pZero] using portsEleven
  obtain ⟨_, wSecond, _, _, _, _, _, _, portsTwelve⟩ :=
    zero_return_low_p_next _ _ _ portsZero cellEleven
  have inverseNine := (same_zero_mode_two_column_inlet t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef raw).2
  obtain ⟨_, _, _, _, _, _, zLow, zHigh, yLow, yHigh,
    xLow, xHigh, _, _, rBalance, _⟩ :=
    alias_inverse_next_phase 9
      (states 9).p.high (states 9).g.high (states 8).b.high
      (labels 9) (states 10)
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R) (columnSum s R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R))
      (actualState R (columnSum s R))
      raw.retained.alias.relative.transfer rfl inverseNine
  have actualInverse : ZeroReturnInverseAt 10
      (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
      (columnSum r R)
      (actualState J (columnSum z J)) (actualState J (columnSum y J))
      (actualState J (columnSum x J)) (actualState R (columnSum r R)) := by
    refine ⟨?_, ?_, ⟨zLow, ?_⟩, ⟨yLow, ?_⟩, ⟨xLow, xHigh⟩,
      ⟨?_, raw.r_next_reflected⟩, rBalance⟩
    · intro a lower upper
      exact ⟨same_actual_map_cell (orbit 196 (t - 13)) R J r x
          raw.r_canonical raw.r_map a (by omega) (by omega),
        same_actual_map_cell (orbit 196 (t - 12)) J J x y
          raw.x_canonical raw.x_map a (by omega) (by omega),
        same_actual_map_cell (orbit 196 (t - 11)) J J y z
          raw.y_canonical raw.y_map a (by omega) (by omega),
        same_actual_map_cell (orbit 196 (t - 10)) J J z w
          raw.incoming.canonical raw.incoming.same_digits a (by omega) (by omega)⟩
    · intro a lower upper
      exact ⟨raw.r_ending, raw.x_ending, raw.y_ending, raw.incoming.ending⟩
    · omega
    · omega
    · exact raw.r_map.carry_bounds 10 (by omega)
  have restricted := zero_return_inverse_restriction 10
    (columnSum w J) (columnSum z J) (columnSum y J) (columnSum x J)
    (columnSum r R)
    (actualState J (columnSum z J)) (actualState J (columnSum y J))
    (actualState J (columnSum x J)) (actualState R (columnSum r R))
    actualInverse wFirst wSecond
  have wThird : (labels 12).w = 9 := restricted.third_columns.2.2.2
  obtain ⟨_, _, _, _, _, _, _, blocked⟩ :=
    zero_return_second_nine_next _ _ _ portsTwelve cellTwelve wThird
  exact high_eight_cell_impossible _ _ _ blocked cellThirteen

theorem actual_original16_zero_return_excluded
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
                  (controlAt J (witnessWords L W U K J d e g h p u v w) 10).g.high = 1) ∧ gRef = 1) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_zero_reflected_nine_excluded
        t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry
        h p U K history terminal third previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard, boundary,
    forbiddenMode, anotherOdd, sigma, tau, xi,
    y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit, lowNine, hExcluded, nextG⟩ :=
      branches parity alias
  have excluded := same_zero_return_excluded t L W U K J R
    d e g h p u v w z y x r s parity bits pRef gRef lowNine
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming, inside, odd,
    portsDiffer, suffixGuard, boundary, forbiddenMode, anotherOdd,
    sigma, tau, xi, y, x, r, s, R, pRef, gRef, actualHistory,
    sumBits, yWord, xWord, rWord, pZero, exit, excluded.1, hExcluded,
    nextG, excluded.2⟩
end Direct196Nongrowth.KFourZeroReturnNineBalanceExclusion
