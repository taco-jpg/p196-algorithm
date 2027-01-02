import P196.Direct196Nongrowth.KFourCompletedControlResidue

/-!
The SAME gamma-zero/E14 successor of NineReturnState.
Every ordinary carry, reflected carry, and delay is retained. The two
true terminal blocks are checked with their actual extra/center fields.
The coefficient9 alias remains explicit; no bp0 -> alpha1 restriction
or arbitrary-continuation residue theorem is asserted.

SOURCE_ONLY_UNCOMPILED. No transition generation, search, compiler/native
execution, or parent-checker replay. The private cell_data proof below
is copied literally from selected5dc8, with its original owner retained.
-/
namespace Direct196Nongrowth.KFourCompletedGammaZeroTransfer

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourCompletedControlResidue

set_option autoImplicit false
set_option Elab.async false

private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

/-- bw/bp/alpha are the old cut7 bits; ww/pp/bb are the new genuine bits. -/
def FourteenState (bw bp alpha ww pp bb : Nat) : NineControl :=
  ⟨⟨1, bw, ww, Int.ofNat (5 + 2 * bp + ww - bw), true⟩,
    ⟨0, 0, bp, -1, true⟩,
    ⟨0, 1, 1 - bp, -1, true⟩,
    ⟨1, bp, pp, Int.ofNat (2 + pp - bp), true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨1, 0, 0, 9, true⟩,
    ⟨0, 1, 1, -1, true⟩,
    ⟨0, 1, alpha, -1, true⟩,
    ⟨0, 1 - alpha, bb, -1, true⟩⟩

structure FourteenStepAt (bw bp alpha beta : Nat)
    (x : NineLabels) (next : NineControl) : Prop where
  cell : NineCell (NineReturnState bw bp 0 alpha beta) x next
  source_bits : bw ≤ 1 ∧ bp ≤ 1 ∧ alpha ≤ 1 ∧ beta ≤ 1 ∧ alpha + beta ≤ 1
  coefficients :
    x.w = 5 + 2 * bp + 9 * bw ∧ x.v = 5 + 2 * bp ∧
    x.u = 10 + 5 * bp ∧ x.p = 2 + 9 * bp ∧
    x.h = 9 ∧ x.g = 9 ∧ x.e = 14 ∧ x.a = 9 ∧
    x.b = 9 * (1 - alpha)
  reflected :
    next.v.high = bp ∧ next.u.high = 1 - bp ∧
    next.h.high = 0 ∧ next.g.high = 0 ∧
    next.e.high = 1 ∧ next.a.high = alpha
  b_modes :
    (alpha = 0 ∧ next.b.high = beta ∧ x.d = 9 * (1 - beta)) ∨
    (alpha = 1 ∧ beta = 0 ∧ x.d = 1 + next.b.high)
  free_bits : next.w.high ≤ 1 ∧ next.p.high ≤ 1 ∧ next.b.high ≤ 1
  successor :
    next = FourteenState bw bp alpha next.w.high next.p.high next.b.high
  pair_mass : 2 * x.e = 28 ∧ (2 * x.e) % 3 = 1

theorem nine_return_gamma_zero_step
    (bw bp alpha beta : Nat)
    (bwBit : bw ≤ 1) (bpBit : bp ≤ 1)
    (aBit : alpha ≤ 1) (bBit : beta ≤ 1) (ab : alpha + beta ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (NineReturnState bw bp 0 alpha beta) x next) :
    FourteenStepAt bw bp alpha beta x next := by
  obtain ⟨wBound, wBit, wReflected, wEmit, wLow⟩ := cell_data _ _ _ _ cell.w
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ cell.v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ cell.u
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, arBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, brBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [NineReturnState, emit] at wReflected wEmit wLow vReflected vEmit vLow
    uReflected uEmit uLow pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  have selected :
      x.w = 5 + 2 * bp + 9 * bw ∧ x.v = 5 + 2 * bp ∧
      x.u = 10 + 5 * bp ∧ x.p = 2 + 9 * bp ∧
      x.h = 9 ∧ x.g = 9 ∧ x.e = 14 ∧ x.a = 9 ∧
      x.b = 9 * (1 - alpha) ∧
      next.v.high = bp ∧ next.u.high = 1 - bp ∧
      next.h.high = 0 ∧ next.g.high = 0 ∧
      next.e.high = 1 ∧ next.a.high = alpha := by omega
  rcases selected with ⟨hw, hv, hu, hp, hh, hg, he, ha, hb,
    bv, bu, bh, bg, be, ba⟩
  have bModes :
      (alpha = 0 ∧ next.b.high = beta ∧ x.d = 9 * (1 - beta)) ∨
      (alpha = 1 ∧ beta = 0 ∧ x.d = 1 + next.b.high) := by omega
  have wl : (5 + 2 * bp + 9 * bw) / 10 = bw := by omega
  have wm : (5 + 2 * bp + 9 * bw + next.w.high) % 10 =
      5 + 2 * bp + next.w.high - bw := by omega
  have vl : (5 + 2 * bp) / 10 = 0 := by omega
  have ul : (10 + 5 * bp + 1) / 10 = 1 := by omega
  have pl : (2 + 9 * bp + 1) / 10 = bp := by omega
  have pm : (2 + 9 * bp + next.p.high) % 10 =
      2 + next.p.high - bp := by omega
  have bl : (9 * (1 - alpha) + 1) / 10 = 1 - alpha := by omega
  have sw := cell.w.1.2.2.2.2
  have sv := cell.v.1.2.2.2.2
  have su := cell.u.1.2.2.2.2
  have sp := cell.p.1.2.2.2.2
  have sh := cell.h.1.2.2.2.2
  have sg := cell.g.1.2.2.2.2
  have se := cell.e.1.2.2.2.2
  have sa := cell.a.1.2.2.2.2
  have sb := cell.b.1.2.2.2.2
  simp [NineReturnState, nextState, hw, hv, hu, hp, hh, hg, he, ha, hb,
    bv, bu, bh, bg, be, ba, wl, wm, vl, ul, pl, pm, bl]
    at sw sv su sp sh sg se sa sb
  have state :
      next = FourteenState bw bp alpha next.w.high next.p.high next.b.high := by
    cases next
    simp only [FourteenState, NineControl.mk.injEq]
    exact ⟨sw, sv, su, sp, sh, sg, se, sa, sb⟩
  exact ⟨cell, ⟨bwBit, bpBit, aBit, bBit, ab⟩,
    ⟨hw, hv, hu, hp, hh, hg, he, ha, hb⟩,
    ⟨bv, bu, bh, bg, be, ba⟩, bModes, ⟨wBit, pBit, brBit⟩, state,
    ⟨by omega, by omega⟩⟩

/-- The W/V/U/P true-center chain already rejects every even completion. -/
theorem fourteen_even_impossible
    (bw bp alpha ww pp bb : Nat) (bwBit : bw ≤ 1) (bpBit : bp ≤ 1)
    (next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock (FourteenState bw bp alpha ww pp bb)
      next x center before after) : False := by
  have wEnd := block.w_end
  have vEnd := block.v_end
  have uEnd := block.u_end
  have pEnd := block.p_end
  have hReflected := block.pair_h.1.2.2.2.1
  simp [FourteenState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at wEnd vEnd uEnd pEnd hReflected
  omega

/-- The tempting E16 pair has true E-extra11, A-pair14, A-extra4,
    and B-pair/extra9. Its final B ordinary/reflected equality forces
    reflected0, hence D-extra18. The D-extra bound rejects this completion. -/
theorem fourteen_odd_impossible
    (bw bp alpha ww pp bb : Nat) (bpBit : bp ≤ 1) (aBit : alpha ≤ 1)
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (FourteenState bw bp alpha ww pp bb)
      next lastState x hCenter gCenter last before after) : False := by
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ block.pair_v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ block.pair_u
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, arBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, brBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have dLow := block.d_pair_low
  simp [FourteenState, emit] at vReflected vEmit vLow uReflected uEmit uLow
    pReflected pEmit pLow hReflected hEmit hLow gReflected gEmit gLow
    eReflected eEmit eLow aReflected aEmit aLow bReflected bEmit bLow
  have noEighteen : x.e ≠ 18 := by
    intro selected
    omega
  have vEnd := block.v_end
  have uEnd := block.u_end
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  rw [block.pair_v.1.2.2.2.2] at vEnd
  rw [block.pair_u.1.2.2.2.2] at uEnd
  rw [block.pair_p.1.2.2.2.2] at pEnd
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  simp [FourteenState, TerminalLink, Terminal, terminalExtra, terminalCenter,
    nextState] at vEnd uEnd pEnd hEnd gEnd
  have selected :
      bp = 0 ∧ pp = 1 ∧ x.p = 10 ∧ x.h = 3 ∧ x.g = 7 ∧ x.e = 16 ∧
      hCenter = 2 ∧ gCenter = 4 ∧ last.e = 11 ∧ alpha = 1 := by omega
  rcases selected with ⟨hbp, hpp, hp, hh, hg, he, hc, gc, le, ha⟩
  obtain ⟨eeBound, eeBit, eeReflected, eeEmit, eeLow⟩ :=
    cell_data _ _ _ _ block.extra_e
  obtain ⟨aeBound, aeBit, aeReflected, aeEmit, aeLow⟩ :=
    cell_data _ _ _ _ block.extra_a
  obtain ⟨beBound, beBit, beReflected, beEmit, beLow⟩ :=
    cell_data _ _ _ _ block.extra_b
  rw [block.pair_e.1.2.2.2.2] at eeReflected eeEmit eeLow
  rw [block.pair_a.1.2.2.2.2] at aeReflected aeEmit aeLow
  rw [block.pair_b.1.2.2.2.2] at beReflected beEmit beLow
  simp [FourteenState, nextState, emit] at eeReflected eeEmit eeLow
    aeReflected aeEmit aeLow beReflected beEmit beLow
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.extra_e.1.2.2.2.2, block.pair_e.1.2.2.2.2] at eEnd
  rw [block.extra_a.1.2.2.2.2, block.pair_a.1.2.2.2.2] at aEnd
  rw [block.extra_b.1.2.2.2.2, block.pair_b.1.2.2.2.2] at bEnd
  simp [FourteenState, TerminalLink, Terminal, terminalExtra, terminalCenter,
    nextState] at eEnd aEnd bEnd
  have forced :
      next.e.high = 1 ∧ x.a = 14 ∧ next.a.high = 0 ∧ x.b = 9 ∧
      last.a = 4 ∧ last.b = 9 ∧ next.b.low = 0 ∧
      lastState.b.high = 0 ∧ last.d = 18 := by omega
  have extraLow := block.d_extra_low
  omega

/-- The alpha0 coefficient9 alias has a genuine next control. -/
def FourteenAliasState (pRef gRef bRef : Nat) : NineControl :=
  ⟨⟨1, 1, 0, 9, true⟩,
    ⟨0, 0, 1, -1, true⟩,
    ⟨0, 1, 1, -1, true⟩,
    ⟨1, 0, pRef, Int.ofNat pRef, true⟩,
    ⟨0, 0, 0, -1, true⟩,
    ⟨1, 0, gRef, Int.ofNat (5 + gRef), true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, bRef, -1, true⟩⟩

structure FourteenAliasStepAt (bw ww pp bb : Nat)
    (x : NineLabels) (next : NineControl) : Prop where
  cell : NineCell (FourteenState bw 0 0 ww pp bb) x next
  entry_restriction : bw = 1 ∧ ww = 0 ∧ pp = 0
  coefficients :
    x.w = 9 ∧ x.v = 4 ∧ x.u = 9 ∧ x.p = 0 ∧ x.h = 2 ∧
    x.g = 5 ∧ x.e = 14 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 9 * (1 - bb)
  reflected :
    next.w.high = 0 ∧ next.v.high = 1 ∧ next.u.high = 1 ∧
    next.h.high = 0 ∧ next.e.high = 0 ∧ next.a.high = 0 ∧ next.b.high = bb
  free_bits : next.p.high ≤ 1 ∧ next.g.high ≤ 1 ∧ bb ≤ 1
  successor : next = FourteenAliasState next.p.high next.g.high bb
  pair_mass : 2 * x.e = 28 ∧ (2 * x.e) % 3 = 1

theorem fourteen_alpha_zero_step
    (bw ww pp bb : Nat)
    (bwBit : bw ≤ 1) (wwBit : ww ≤ 1) (ppBit : pp ≤ 1) (bbBit : bb ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (FourteenState bw 0 0 ww pp bb) x next) :
    FourteenAliasStepAt bw ww pp bb x next := by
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
  simp [FourteenState, emit] at wReflected wEmit wLow vReflected vEmit vLow
    uReflected uEmit uLow pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  have selected :
      bw = 1 ∧ ww = 0 ∧ pp = 0 ∧
      x.w = 9 ∧ x.v = 4 ∧ x.u = 9 ∧ x.p = 0 ∧ x.h = 2 ∧
      x.g = 5 ∧ x.e = 14 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 9 * (1 - bb) ∧
      next.w.high = 0 ∧ next.v.high = 1 ∧ next.u.high = 1 ∧
      next.h.high = 0 ∧ next.e.high = 0 ∧ next.a.high = 0 ∧
      next.b.high = bb := by omega
  rcases selected with ⟨hbw, hww, hpp, hw, hv, hu, hp, hh, hg, he, ha, hb,
    hd, bwNext, bvNext, buNext, bhNext, beNext, baNext, bbNext⟩
  have pm : next.p.high % 10 = next.p.high := by omega
  have gm : (5 + next.g.high) % 10 = 5 + next.g.high := by omega
  have sw := cell.w.1.2.2.2.2
  have sv := cell.v.1.2.2.2.2
  have su := cell.u.1.2.2.2.2
  have sp := cell.p.1.2.2.2.2
  have sh := cell.h.1.2.2.2.2
  have sg := cell.g.1.2.2.2.2
  have se := cell.e.1.2.2.2.2
  have sa := cell.a.1.2.2.2.2
  have sb := cell.b.1.2.2.2.2
  simp [FourteenState, nextState, hbw, hww, hpp, hw, hv, hu, hp, hh, hg,
    he, ha, hb, bwNext, bvNext, buNext, bhNext, beNext, baNext, bbNext, pm, gm]
    at sw sv su sp sh sg se sa sb
  have state : next = FourteenAliasState next.p.high next.g.high bb := by
    cases next
    simp only [FourteenAliasState, NineControl.mk.injEq]
    exact ⟨sw, sv, su, sp, sh, sg, se, sa, sb⟩
  exact ⟨cell, ⟨hbw, hww, hpp⟩,
    ⟨hw, hv, hu, hp, hh, hg, he, ha, hb, hd⟩,
    ⟨bwNext, bvNext, buNext, bhNext, beNext, baNext, bbNext⟩,
    ⟨pBit, gBit, bbBit⟩, state, ⟨by omega, by omega⟩⟩

/-- A symbolic local cell, not a complete ResidualTrace or actual196 row.
It preserves both free P/G reflected bits and both B coefficient9 cuts. -/
theorem fourteen_alias_local_cell
    (pRef gRef bRef : Nat)
    (pBit : pRef ≤ 1) (gBit : gRef ≤ 1) (bBit : bRef ≤ 1) :
    NineBounds (FourteenState 1 0 0 0 0 bRef) ∧
    NineBounds (FourteenAliasState pRef gRef bRef) ∧
    NineCell (FourteenState 1 0 0 0 0 bRef)
      ⟨9, 4, 9, 0, 2, 5, 14, 9, 9, 9 * (1 - bRef)⟩
      (FourteenAliasState pRef gRef bRef) := by
  have pm : pRef % 10 = pRef := by omega
  have gm : (5 + gRef) % 10 = 5 + gRef := by omega
  have br : (9 + bRef) / 10 = bRef := by omega
  have bm : (9 + bRef) % 10 = 9 * (1 - bRef) := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [NineBounds, FixedStateBounds, FourteenState]
    omega
  · simp [NineBounds, FixedStateBounds, FourteenAliasState]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, FourteenState,
        FourteenAliasState, pm, gm, br, bm] <;> omega

/-- The complete parent conclusion is first; the SAME selected cells remain. -/
structure CompletedGammaZeroAt
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) : Prop where
  retained :
    ResidualTrace n parity states labels flags ∧ states 5 = completedControl ∧
      7 ≤ n ∧ (labels 6).e = 7 ∧ (labels 6).a = 16 ∧
      (labels 6).b = 12 + (states 7).a.high ∧
      (labels 6).d = 5 + 2 * (states 7).a.high + (states 7).b.high ∧
      (states 7).a.high + (states 7).b.high ≤ 1 ∧
      states 7 = NineReturnState (states 7).w.high (states 7).p.high
        (states 7).g.high (states 7).a.high (states 7).b.high
  nine : (labels 5).e = 9
  gamma_zero : (states 7).g.high = 0
  room : 8 < n
  transfer :
    FourteenStepAt (states 7).w.high (states 7).p.high
      (states 7).a.high (states 7).b.high (labels 7) (states 8)
  accumulated_pair_mass :
    2 * (labels 5).e + 2 * (labels 6).e + 2 * (labels 7).e = 60

theorem actual_completed_gamma_zero
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (entry : states 5 = completedControl) (interior : 5 < n)
    (nine : (labels 5).e = 9) (gammaZero : (states 7).g.high = 0) :
    CompletedGammaZeroAt n parity states labels flags := by
  have parent := actual_completed_nine_return n parity states labels flags
    trace entry interior nine
  have baseRoom := parent.2.2.1
  have sumBits := parent.2.2.2.2.2.2.2.1
  have stateSeven :
      states 7 = NineReturnState (states 7).w.high (states 7).p.high
        0 (states 7).a.high (states 7).b.high := by
    simpa [gammaZero] using parent.2.2.2.2.2.2.2.2
  rcases trace.bounded 7 (by omega) (by omega) with
    ⟨wBounds, vBounds, uBounds, pBounds, hBounds, gBounds,
      eBounds, aBounds, bBounds⟩
  have bwBit := wBounds.2.2.1
  have bpBit := pBounds.2.2.1
  have aBit := aBounds.2.2.1
  have bBit := bBounds.2.2.1
  have roomSeven : 7 < n := by
    apply Classical.byContradiction
    intro failure
    have equality : n = 7 := by omega
    subst n
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rw [stateSeven] at block
      exact nine_return_even_impossible _ _ _ _ _ _ _ _ _ _ block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rw [stateSeven] at block
      have selected := nine_return_odd_mass _ _ 0 _ _
        bwBit bpBit (by omega) aBit bBit _ _ _ _ _ _ _ _ block
      have impossible := selected.2.2.2.1
      omega
  have cell := (trace.steps 7 (by omega) roomSeven).1
  rw [stateSeven] at cell
  have supplied := nine_return_gamma_zero_step _ _ _ _
    bwBit bpBit aBit bBit sumBits (labels 7) (states 8) cell
  have roomEight : 8 < n := by
    apply Classical.byContradiction
    intro failure
    have equality : n = 8 := by omega
    subst n
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rw [supplied.successor] at block
      exact fourteen_even_impossible _ _ _ _ _ _ bwBit bpBit _ _ _ _ _ block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rw [supplied.successor] at block
      exact fourteen_odd_impossible _ _ _ _ _ _ bpBit aBit _ _ _ _ _ _ _ _ block
  have sixE := parent.2.2.2.1
  have sevenE := supplied.coefficients.2.2.2.2.2.2.1
  exact ⟨parent, nine, gammaZero, roomEight, supplied, by omega⟩

/-- The alpha0 alias is narrowed by the actual next cell, not discarded.
No terminal completion or arbitrary suffix residue is supplied here. -/
theorem actual_completed_gamma_zero_alias
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (given : CompletedGammaZeroAt n parity states labels flags)
    (bpZero : (states 7).p.high = 0)
    (alphaZero : (states 7).a.high = 0) :
    CompletedGammaZeroAt n parity states labels flags ∧
      (states 7).p.high = 0 ∧ (states 7).a.high = 0 ∧
      FourteenAliasStepAt (states 7).w.high (states 8).w.high
        (states 8).p.high (states 8).b.high (labels 8) (states 9) ∧
      9 ≤ n ∧
      2 * (labels 5).e + 2 * (labels 6).e + 2 * (labels 7).e +
        2 * (labels 8).e = 88 := by
  have trace := given.retained.1
  have current := given.transfer.successor
  simp only [bpZero, alphaZero] at current
  have cell := (trace.steps 8 (by omega) given.room).1
  rw [current] at cell
  have supplied := fourteen_alpha_zero_step _ _ _ _
    given.transfer.source_bits.1
    given.transfer.free_bits.1
    given.transfer.free_bits.2.1
    given.transfer.free_bits.2.2
    (labels 8) (states 9) cell
  have mass := given.accumulated_pair_mass
  have nextMass := supplied.pair_mass.1
  exact ⟨given, bpZero, alphaZero, supplied, by omega, by omega⟩

/-- Unresolved arbitrary-continuation obligation at the exact new cut8.
The fixed preceding E pairs contribute60, so this SAME suffix still needs
residue2. This is a definition of a goal, not an axiom or a proved theorem. -/
def FourteenSuffixResidueNeeded : Prop :=
  ∀ (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags),
    CompletedGammaZeroAt n parity states labels flags →
    match parity with
    | .even =>
      ∀ center : LastFour,
        EvenCenterBlock (states n) (states (n + 1)) (labels n) center
          (flags n) (flags (n + 2)) →
        (2 * DecimalMass.wordSum (fun offset => (labels (8 + offset)).e)
          (n - 8 + 1) + center.e) % 3 = 2
    | .odd =>
      ∀ (hCenter gCenter : Nat) (last : LastFour),
        OddCenterBlock (states n) (states (n + 1)) (states (n + 2))
          (labels n) hCenter gCenter last (flags n) (flags (n + 2)) →
        (2 * DecimalMass.wordSum (fun offset => (labels (8 + offset)).e)
          (n - 8 + 1) + 2 * last.e) % 3 = 2

end Direct196Nongrowth.KFourCompletedGammaZeroTransfer
