import P196.Direct196Nongrowth.KFourAliasNineExitRelation

/-!
Exact E4 successor ports and genuine terminal bases. The mass32 odd
terminal is consistent with, not a counterexample to, the required
residue2 after an E4 pair. All definitions retain the original W/V/U
states. No arbitrary-length potential or actual196 exclusion is proved.
SOURCE_ONLY_UNCOMPILED; no search, transition generation, compiler/native
execution, or parent replay.
-/
namespace Direct196Nongrowth.KFourAliasFourTerminalPorts

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourAliasNineExitRelation

set_option autoImplicit false
set_option Elab.async false

private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

def FourZeroState (w v u : State) (q pr gr b : Nat) : NineControl :=
  ⟨w, v, u, ⟨1, q, pr, Int.ofNat (4 + pr - q), true⟩,
    ⟨0, 1, 0, -1, true⟩, ⟨1, 0, gr, Int.ofNat gr, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, b, -1, true⟩⟩

def FourNineState (w v u : State) (q pr b : Nat) : NineControl :=
  ⟨w, v, u, ⟨1, q, pr, Int.ofNat (3 + pr - q), true⟩,
    ⟨0, 0, 1, -1, true⟩, ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, b, -1, true⟩⟩

def FourFourteenState (w v u : State) (q pr b : Nat) : NineControl :=
  ⟨w, v, u, ⟨1, q, pr, Int.ofNat (8 + pr - q), true⟩,
    ⟨0, 1, 1, -1, true⟩, ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, b, -1, true⟩⟩


/-- The entire incoming NineCell remains first. No W/V/U row is reselected. -/
theorem alias_nine_four_states
    (pRef gRef ww pp gg bRef : Nat) (x : NineLabels) (next : NineControl)
    (cell : NineCell (AliasNineState pRef gRef ww pp gg bRef) x next)
    (modes : AliasNinePairModesAt pRef gRef ww pp gg bRef x next)
    (four : x.e = 4) :
    NineCell (AliasNineState pRef gRef ww pp gg bRef) x next ∧
      ((gg = 0 ∧
        next = FourZeroState next.w next.v next.u pp next.p.high next.g.high bRef) ∨
       (gg = 1 ∧
        ((x.h = 9 ∧
          next = FourNineState next.w next.v next.u pp next.p.high bRef) ∨
         (x.h = 14 ∧
          next = FourFourteenState next.w next.v next.u pp next.p.high bRef)))) := by
  rcases modes.bounded with ⟨wBounds, vBounds, uBounds, pBounds, hBounds,
    gBounds, eBounds, aBounds, bBounds⟩
  have pBit : pRef ≤ 1 := by simpa [AliasNineState] using vBounds.2.2.1
  have qBit : pp ≤ 1 := by simpa [AliasNineState] using pBounds.2.2.1
  have prBit := cell.p.1.2.2.1
  have grBit := cell.g.1.2.2.1
  rcases modes.common with ⟨ha, hb, hd, be, ba, bb, al, bl⟩
  rcases modes.four four with ⟨gOne, gl, pl, el, branches⟩
  have sp := cell.p.1.2.2.2.2
  have sh := cell.h.1.2.2.2.2
  have sg := cell.g.1.2.2.2.2
  have se := cell.e.1.2.2.2.2
  have sa := cell.a.1.2.2.2.2
  have sb := cell.b.1.2.2.2.2
  refine ⟨cell, ?_⟩
  rcases branches with zero | one
  · rcases zero with ⟨rZero, hp, hh, hg, bh, hl⟩
    have pq : (4 + 9 * pp + pRef) / 10 = pp := by omega
    have pm : (4 + 9 * pp + next.p.high) % 10 = 4 + next.p.high - pp := by omega
    have gm : next.g.high % 10 = next.g.high := by omega
    simp [AliasNineState, nextState, gOne, hp, hh, hg, four, ha, hb,
      be, ba, bb, bh, pq, pm, gm] at sp sh sg se sa sb
    refine Or.inl ⟨rZero, ?_⟩
    cases next
    simp only [FourZeroState, NineControl.mk.injEq]
    exact ⟨rfl, rfl, rfl, sp, sh, sg, se, sa, sb⟩
  · rcases one with ⟨rOne, hg, bh, bg, alternatives⟩
    refine Or.inr ⟨rOne, ?_⟩
    rcases alternatives with low | high
    · rcases low with ⟨hp, hh, hl⟩
      have pq : (3 + 9 * pp + pRef) / 10 = pp := by omega
      have pm : (3 + 9 * pp + next.p.high) % 10 = 3 + next.p.high - pp := by omega
      simp [AliasNineState, nextState, gOne, hp, hh, hg, four, ha, hb,
        be, ba, bb, bh, bg, pq, pm] at sp sh sg se sa sb
      refine Or.inl ⟨hh, ?_⟩
      cases next
      simp only [FourNineState, NineControl.mk.injEq]
      exact ⟨rfl, rfl, rfl, sp, sh, sg, se, sa, sb⟩
    · rcases high with ⟨hp, hh, hl⟩
      have pq : (8 + 9 * pp + pRef) / 10 = pp := by omega
      have pm : (8 + 9 * pp + next.p.high) % 10 = 8 + next.p.high - pp := by omega
      simp [AliasNineState, nextState, gOne, hp, hh, hg, four, ha, hb,
        be, ba, bb, bh, bg, pq, pm] at sp sh sg se sa sb
      refine Or.inr ⟨hh, ?_⟩
      cases next
      simp only [FourFourteenState, NineControl.mk.injEq]
      exact ⟨rfl, rfl, rfl, sp, sh, sg, se, sa, sb⟩


theorem four_zero_even_impossible
    (w v u : State) (q pr gr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (grBit : gr ≤ 1) (bEntry : b ≤ 1)
    (next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock (FourZeroState w v u q pr gr b)
      next x center before after) : False := by
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have pairLow := block.d_pair_low
  have centerLow := block.d_center_low
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  rw [block.pair_e.1.2.2.2.2] at eEnd
  rw [block.pair_a.1.2.2.2.2] at aEnd
  rw [block.pair_b.1.2.2.2.2] at bEnd
  simp [FourZeroState, emit] at hReflected hEmit hLow gReflected gEmit gLow
    eReflected eEmit eLow aReflected aEmit aLow bReflected bEmit bLow
  simp [FourZeroState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at pEnd hEnd gEnd eEnd aEnd bEnd
  omega

theorem four_zero_odd_profile
    (w v u : State) (q pr gr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (grBit : gr ≤ 1) (bEntry : b ≤ 1)
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (FourZeroState w v u q pr gr b)
      next lastState x hCenter gCenter last before after) :
    gr = 1 ∧ b = 1 ∧
      x.p = 2 + 9 * pr ∧ x.h = 6 ∧ x.g = 13 ∧
      x.e = 4 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 0 ∧
      hCenter = 4 ∧ gCenter = 8 ∧
      last.e = 12 ∧ last.a = 5 ∧ last.b = 11 ∧ last.d = 4 ∧
      next.g.high = 0 ∧ next.e.high = 1 ∧ next.a.high = 0 ∧ next.b.high = 1 ∧
      2 * x.e + 2 * last.e = 32 ∧ (2 * x.e + 2 * last.e) % 3 = 2 := by
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have pairLow := block.d_pair_low
  have extraLow := block.d_extra_low
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  rw [block.pair_p.1.2.2.2.2] at pEnd
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  simp [FourZeroState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  simp [FourZeroState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at pEnd hEnd gEnd
  obtain ⟨eeBound, eeBit, eeReflected, eeEmit, eeLow⟩ :=
    cell_data _ _ _ _ block.extra_e
  obtain ⟨aeBound, aeBit, aeReflected, aeEmit, aeLow⟩ :=
    cell_data _ _ _ _ block.extra_a
  obtain ⟨beBound, beBit, beReflected, beEmit, beLow⟩ :=
    cell_data _ _ _ _ block.extra_b
  rw [block.pair_e.1.2.2.2.2] at eeReflected eeEmit eeLow
  rw [block.pair_a.1.2.2.2.2] at aeReflected aeEmit aeLow
  rw [block.pair_b.1.2.2.2.2] at beReflected beEmit beLow
  simp [FourZeroState, nextState, emit] at eeReflected eeEmit eeLow
    aeReflected aeEmit aeLow beReflected beEmit beLow
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.extra_e.1.2.2.2.2, block.pair_e.1.2.2.2.2] at eEnd
  rw [block.extra_a.1.2.2.2.2, block.pair_a.1.2.2.2.2] at aEnd
  rw [block.extra_b.1.2.2.2.2, block.pair_b.1.2.2.2.2] at bEnd
  simp [FourZeroState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at eEnd aEnd bEnd
  omega

theorem four_nine_even_impossible
    (w v u : State) (q pr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (bEntry : b ≤ 1)
    (next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock (FourNineState w v u q pr b)
      next x center before after) : False := by
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have pairLow := block.d_pair_low
  have centerLow := block.d_center_low
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  rw [block.pair_e.1.2.2.2.2] at eEnd
  rw [block.pair_a.1.2.2.2.2] at aEnd
  rw [block.pair_b.1.2.2.2.2] at bEnd
  simp [FourNineState, emit] at hReflected hEmit hLow gReflected gEmit gLow
    eReflected eEmit eLow aReflected aEmit aLow bReflected bEmit bLow
  simp [FourNineState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at pEnd hEnd gEnd eEnd aEnd bEnd
  omega

theorem four_nine_odd_impossible
    (w v u : State) (q pr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (bEntry : b ≤ 1)
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (FourNineState w v u q pr b)
      next lastState x hCenter gCenter last before after) : False := by
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have pairLow := block.d_pair_low
  have extraLow := block.d_extra_low
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  rw [block.pair_p.1.2.2.2.2] at pEnd
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  simp [FourNineState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  simp [FourNineState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at pEnd hEnd gEnd
  obtain ⟨eeBound, eeBit, eeReflected, eeEmit, eeLow⟩ :=
    cell_data _ _ _ _ block.extra_e
  obtain ⟨aeBound, aeBit, aeReflected, aeEmit, aeLow⟩ :=
    cell_data _ _ _ _ block.extra_a
  obtain ⟨beBound, beBit, beReflected, beEmit, beLow⟩ :=
    cell_data _ _ _ _ block.extra_b
  rw [block.pair_e.1.2.2.2.2] at eeReflected eeEmit eeLow
  rw [block.pair_a.1.2.2.2.2] at aeReflected aeEmit aeLow
  rw [block.pair_b.1.2.2.2.2] at beReflected beEmit beLow
  simp [FourNineState, nextState, emit] at eeReflected eeEmit eeLow
    aeReflected aeEmit aeLow beReflected beEmit beLow
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.extra_e.1.2.2.2.2, block.pair_e.1.2.2.2.2] at eEnd
  rw [block.extra_a.1.2.2.2.2, block.pair_a.1.2.2.2.2] at aEnd
  rw [block.extra_b.1.2.2.2.2, block.pair_b.1.2.2.2.2] at bEnd
  simp [FourNineState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at eEnd aEnd bEnd
  omega

theorem four_fourteen_even_impossible
    (w v u : State) (q pr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (bEntry : b ≤ 1)
    (next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock (FourFourteenState w v u q pr b)
      next x center before after) : False := by
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have pairLow := block.d_pair_low
  have centerLow := block.d_center_low
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  rw [block.pair_e.1.2.2.2.2] at eEnd
  rw [block.pair_a.1.2.2.2.2] at aEnd
  rw [block.pair_b.1.2.2.2.2] at bEnd
  simp [FourFourteenState, emit] at hReflected hEmit hLow gReflected gEmit gLow
    eReflected eEmit eLow aReflected aEmit aLow bReflected bEmit bLow
  simp [FourFourteenState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at pEnd hEnd gEnd eEnd aEnd bEnd
  omega

theorem four_fourteen_odd_impossible
    (w v u : State) (q pr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (bEntry : b ≤ 1)
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (FourFourteenState w v u q pr b)
      next lastState x hCenter gCenter last before after) : False := by
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ block.pair_b
  have pairLow := block.d_pair_low
  have extraLow := block.d_extra_low
  have pEnd := block.p_end
  have hEnd := block.h_end
  have gEnd := block.g_end
  rw [block.pair_p.1.2.2.2.2] at pEnd
  rw [block.pair_h.1.2.2.2.2] at hEnd
  rw [block.pair_g.1.2.2.2.2] at gEnd
  simp [FourFourteenState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  simp [FourFourteenState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at pEnd hEnd gEnd
  obtain ⟨eeBound, eeBit, eeReflected, eeEmit, eeLow⟩ :=
    cell_data _ _ _ _ block.extra_e
  obtain ⟨aeBound, aeBit, aeReflected, aeEmit, aeLow⟩ :=
    cell_data _ _ _ _ block.extra_a
  obtain ⟨beBound, beBit, beReflected, beEmit, beLow⟩ :=
    cell_data _ _ _ _ block.extra_b
  rw [block.pair_e.1.2.2.2.2] at eeReflected eeEmit eeLow
  rw [block.pair_a.1.2.2.2.2] at aeReflected aeEmit aeLow
  rw [block.pair_b.1.2.2.2.2] at beReflected beEmit beLow
  simp [FourFourteenState, nextState, emit] at eeReflected eeEmit eeLow
    aeReflected aeEmit aeLow beReflected beEmit beLow
  have eEnd := block.e_end
  have aEnd := block.a_end
  have bEnd := block.b_end
  rw [block.extra_e.1.2.2.2.2, block.pair_e.1.2.2.2.2] at eEnd
  rw [block.extra_a.1.2.2.2.2, block.pair_a.1.2.2.2.2] at aEnd
  rw [block.extra_b.1.2.2.2.2, block.pair_b.1.2.2.2.2] at bEnd
  simp [FourFourteenState, nextState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at eEnd aEnd bEnd
  omega


/-- In any genuine continuation the G0 successor must have reflected1.
Its source reflected0 submode is rejected using the actual P output lower bound. -/
theorem four_zero_pair_modes
    (w v u : State) (q pr gr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (grBit : gr ≤ 1) (bEntry : b ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (FourZeroState w v u q pr gr b) x next) :
    gr = 1 ∧ (x.e = 2 ∨ x.e = 3 ∨ x.e = 4) ∧
      x.g = x.e + 9 ∧ next.h.low = 0 ∧ next.g.low = 1 ∧
      next.p.low = pr ∧
      ((x.e = 2 ∧ x.p = 1 + 9 * pr ∧ x.h = 5 ∧ next.h.high = 0) ∨
       (x.e = 3 ∧ x.p = 1 + 9 * pr ∧ x.h = 5 ∧ next.h.high = 1) ∨
       (x.e = 4 ∧ x.p = 2 + 9 * pr ∧ x.h = 6 ∧ next.h.high = 0)) := by
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [FourZeroState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  omega

/-- The H9 alias requires another actual E0 pair, and its old B bit is0. -/
theorem four_nine_pair_modes
    (w v u : State) (q pr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (bEntry : b ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (FourNineState w v u q pr b) x next) :
    b = 0 ∧ x.p = 6 + 9 * pr ∧ x.h = 9 ∧ x.g = 9 ∧ x.e = 0 ∧
      next.p.low = pr ∧ next.h.low = 0 ∧ next.h.high = 1 ∧
      next.g.low = 1 ∧ next.g.high = 1 ∧
      next.e.low = 0 ∧ next.a.low = 0 ∧ next.b.low = 0 ∧
      x.a = next.e.high ∧ x.b = 1 + 2 * next.e.high + next.a.high ∧
      x.d = 3 + 4 * next.e.high + 2 * next.a.high + next.b.high := by
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [FourNineState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  omega

/-- The H14 alias keeps all four lower-row possibilities and every reflected bit. -/
theorem four_fourteen_pair_modes
    (w v u : State) (q pr b : Nat)
    (qBit : q ≤ 1) (prBit : pr ≤ 1) (bEntry : b ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (FourFourteenState w v u q pr b) x next) :
    (x.e = 0 ∨ x.e = 2 ∨ x.e = 3 ∨ x.e = 4) ∧
      x.g = x.e + 9 ∧ next.h.low = 1 ∧ next.g.low = 1 ∧
      next.p.low = pr ∧
      ((x.e = 0 ∧ x.p = 6 + 9 * pr ∧ x.h = 14 ∧ next.h.high = 0 ∧ b = 0) ∨
       (x.e = 2 ∧ x.p = 7 + 9 * pr ∧ x.h = 15 ∧ next.h.high = 0) ∨
       (x.e = 3 ∧ x.p = 7 + 9 * pr ∧ x.h = 15 ∧ next.h.high = 1) ∨
       (x.e = 4 ∧ x.p = 8 + 9 * pr ∧ x.h = 16 ∧ next.h.high = 0)) := by
  obtain ⟨pBound, pBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, gBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, bBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [FourFourteenState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  omega


/-- The two values of ww remain genuine ordinary/reflected alternatives. -/
def ZeroTerminalEntry (ww : Nat) : NineControl :=
  FourZeroState ⟨1, ww, 1, Int.ofNat (3 - ww), true⟩
    ⟨0, 1, 0, -1, true⟩ ⟨0, 0, 1, -1, true⟩ 0 1 1 1

/-- Finished W is retained without an invented further transition. -/
def ZeroTerminalNext (ww : Nat) : NineControl :=
  ⟨(ZeroTerminalEntry ww).w,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 1, -1, true⟩,
    ⟨1, 1, 1, 2, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨1, 1, 0, 3, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 1, -1, true⟩⟩

/-- The six inactive coordinates remain literal; only E/A/B take the extras. -/
def ZeroTerminalLast (ww : Nat) : NineControl :=
  ⟨(ZeroTerminalNext ww).w, (ZeroTerminalNext ww).v,
    (ZeroTerminalNext ww).u, (ZeroTerminalNext ww).p,
    (ZeroTerminalNext ww).h, (ZeroTerminalNext ww).g,
    ⟨0, 1, 1, -1, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨0, 1, 1, -1, true⟩⟩

theorem zero_terminal_bounds (ww : Nat) (bit : ww ≤ 1) :
    NineBounds (AliasNineState 1 1 ww 0 0 1) ∧
      NineBounds (ZeroTerminalEntry ww) ∧
      NineBounds (ZeroTerminalNext ww) ∧
      NineBounds (ZeroTerminalLast ww) := by
  have bits : ww = 0 ∨ ww = 1 := by omega
  rcases bits with rfl | rfl <;>
    simp [NineBounds, FixedStateBounds, AliasNineState,
      ZeroTerminalEntry, ZeroTerminalNext, ZeroTerminalLast, FourZeroState]

theorem zero_terminal_incoming_cell (ww : Nat) (bit : ww ≤ 1) :
    NineCell (AliasNineState 1 1 ww 0 0 1)
      ⟨2 + 9 * ww, 10, 1, 4, 10, 0, 4, 9, 9, 0⟩
      (ZeroTerminalEntry ww) := by
  have bits : ww = 0 ∨ ww = 1 := by omega
  rcases bits with zero | one
  · subst ww
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, AliasNineState,
        ZeroTerminalEntry, FourZeroState]
  · subst ww
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OriginalCell, Transition, emit, nextState, AliasNineState,
        ZeroTerminalEntry, FourZeroState]

theorem zero_terminal_original_block
    (ww : Nat) (bit : ww ≤ 1) (before : HighFlags) :
    OddCenterBlock (ZeroTerminalEntry ww) (ZeroTerminalNext ww)
      (ZeroTerminalLast ww) ⟨14, 7, 15, 11, 6, 13, 4, 9, 9, 0⟩
      4 8 ⟨12, 5, 11, 4⟩ before
      (tickFlags (tickFlags before 4 9 9) 12 5 11) := by
  have bits : ww = 0 ∨ ww = 1 := by omega
  rcases bits with zero | one
  · subst ww
    refine {
      w_end := ?_, pair_v := ?_, pair_u := ?_, pair_p := ?_,
      pair_h := ?_, pair_g := ?_, pair_e := ?_, pair_a := ?_, pair_b := ?_,
      v_end := ?_, u_end := ?_, p_end := ?_, h_end := ?_, g_end := ?_,
      extra_e := ?_, extra_a := ?_, extra_b := ?_,
      e_end := ?_, a_end := ?_, b_end := ?_,
      d_pair_low := ?_, d_extra_low := ?_, flags := ?_ }
    all_goals simp [ZeroTerminalEntry, ZeroTerminalNext, ZeroTerminalLast,
      FourZeroState, OriginalCell, Transition, emit, nextState,
      TerminalLink, Terminal, terminalExtra, terminalCenter]
  · subst ww
    refine {
      w_end := ?_, pair_v := ?_, pair_u := ?_, pair_p := ?_,
      pair_h := ?_, pair_g := ?_, pair_e := ?_, pair_a := ?_, pair_b := ?_,
      v_end := ?_, u_end := ?_, p_end := ?_, h_end := ?_, g_end := ?_,
      extra_e := ?_, extra_a := ?_, extra_b := ?_,
      e_end := ?_, a_end := ?_, b_end := ?_,
      d_pair_low := ?_, d_extra_low := ?_, flags := ?_ }
    all_goals simp [ZeroTerminalEntry, ZeroTerminalNext, ZeroTerminalLast,
      FourZeroState, OriginalCell, Transition, emit, nextState,
      TerminalLink, Terminal, terminalExtra, terminalCenter]

/-- This local continuation is compatible with the requested potential.
It is not a supplied ResidualTrace, CompletedAliasNineAt, or actual196 row. -/
theorem zero_terminal_mass_compatible :
    (2 * 4 + 2 * 12) % 3 = 2 ∧
      (2 * 4 + 2 * 4 + 2 * 12) % 3 = 1 := by
  omega


/-- The SAME completed caller supplies every bit bound and the next-cell
domain. This removes only the H9/B1 submode, not the other E4 exits. -/
theorem actual_completed_four_constraints
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (given : CompletedAliasExitAt n parity states labels flags)
    (four : (labels 10).e = 4) :
    CompletedAliasExitAt n parity states labels flags ∧
      (11 = n → parity = .odd ∧ (states 10).g.high = 0 ∧
        (states 8).b.high = 1 ∧ (states 11).g.high = 1 ∧ (labels 11).e = 4) ∧
      ((states 10).g.high = 0 → (states 11).g.high = 1) ∧
      ((states 10).g.high = 1 → 11 < n) ∧
      ((states 10).g.high = 1 → (labels 10).h = 9 → (states 8).b.high = 0) := by
  have trace := given.relative.trace
  have previousRoom := given.relative.domain.2
  have room : 11 ≤ n := by omega
  rcases trace.bounded 10 (by omega) (by omega) with
    ⟨w10, v10, u10, p10, h10, g10, e10, a10, b10⟩
  rcases trace.bounded 11 (by omega) (by omega) with
    ⟨w11, v11, u11, p11, h11, g11, e11, a11, b11⟩
  rcases trace.bounded 8 (by omega) (by omega) with
    ⟨w8, v8, u8, p8, h8, g8, e8, a8, b8⟩
  have qBit := p10.2.2.1
  have prBit := p11.2.2.1
  have grBit := g11.2.2.1
  have bBit := b8.2.2.1
  have choices := (alias_nine_four_states _ _ _ _ _ _ _ _
    given.relative.cell given.relative.modes four).2
  have boundary :
      11 = n → parity = .odd ∧ (states 10).g.high = 0 ∧
        (states 8).b.high = 1 ∧ (states 11).g.high = 1 ∧ (labels 11).e = 4 := by
    intro equality
    subst n
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rcases choices with zero | one
      · rcases zero with ⟨gZero, entry⟩
        rw [entry] at block
        exact False.elim (four_zero_even_impossible _ _ _ _ _ _ _
          qBit prBit grBit bBit _ _ _ _ _ block)
      · rcases one with ⟨gOne, alternatives⟩
        rcases alternatives with low | high
        · rcases low with ⟨hNine, entry⟩
          rw [entry] at block
          exact False.elim (four_nine_even_impossible _ _ _ _ _ _
            qBit prBit bBit _ _ _ _ _ block)
        · rcases high with ⟨hFourteen, entry⟩
          rw [entry] at block
          exact False.elim (four_fourteen_even_impossible _ _ _ _ _ _
            qBit prBit bBit _ _ _ _ _ block)
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rcases choices with zero | one
      · rcases zero with ⟨gZero, entry⟩
        rw [entry] at block
        have selected := four_zero_odd_profile _ _ _ _ _ _ _
          qBit prBit grBit bBit _ _ _ _ _ _ _ _ block
        rcases selected with ⟨gNext, bOne, hp, hh, hg, he, rest⟩
        exact ⟨rfl, gZero, bOne, gNext, he⟩
      · rcases one with ⟨gOne, alternatives⟩
        rcases alternatives with low | high
        · rcases low with ⟨hNine, entry⟩
          rw [entry] at block
          exact False.elim (four_nine_odd_impossible _ _ _ _ _ _
            qBit prBit bBit _ _ _ _ _ _ _ _ block)
        · rcases high with ⟨hFourteen, entry⟩
          rw [entry] at block
          exact False.elim (four_fourteen_odd_impossible _ _ _ _ _ _
            qBit prBit bBit _ _ _ _ _ _ _ _ block)
  have strict : (states 10).g.high = 1 → 11 < n := by
    intro gOne
    by_cases endNow : 11 = n
    · have impossible := (boundary endNow).2.1
      omega
    · omega
  have zeroNext : (states 10).g.high = 0 → (states 11).g.high = 1 := by
    intro gZero
    by_cases endNow : 11 = n
    · exact (boundary endNow).2.2.2.1
    · have interior : 11 < n := by omega
      have cell := (trace.steps 11 (by omega) interior).1
      rcases choices with zero | one
      · rcases zero with ⟨_, entry⟩
        rw [entry] at cell
        exact (four_zero_pair_modes _ _ _ _ _ _ _
          qBit prBit grBit bBit _ _ cell).1
      · have impossible := one.1
        omega
  have nineB : (states 10).g.high = 1 →
      (labels 10).h = 9 → (states 8).b.high = 0 := by
    intro gOne hNine
    have cell := (trace.steps 11 (by omega) (strict gOne)).1
    rcases choices with zero | one
    · have impossible := zero.1
      omega
    · rcases one with ⟨_, alternatives⟩
      rcases alternatives with low | high
      · rw [low.2] at cell
        exact (four_nine_pair_modes _ _ _ _ _ _
          qBit prBit bBit _ _ cell).1
      · have impossible := high.1
        omega
  exact ⟨given, boundary, zeroNext, strict, nineB⟩


/-- A complete center base for all three E4 exits, with the original blocks. -/
theorem alias_four_odd_mass
    (pRef gRef ww pp gg bRef : Nat) (x y : NineLabels)
    (mid next lastState : NineControl)
    (cell : NineCell (AliasNineState pRef gRef ww pp gg bRef) x mid)
    (modes : AliasNinePairModesAt pRef gRef ww pp gg bRef x mid)
    (four : x.e = 4)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock mid next lastState y hCenter gCenter last before after) :
    2 * y.e + 2 * last.e = 32 ∧
      (2 * y.e + 2 * last.e) % 3 = 2 ∧
      (2 * x.e + 2 * y.e + 2 * last.e) % 3 = 1 := by
  rcases modes.bounded with ⟨wb, vb, ub, pb, hb, gb, eb, ab, bb⟩
  have qBit : pp ≤ 1 := by simpa [AliasNineState] using pb.2.2.1
  have bBit : bRef ≤ 1 := by simpa [AliasNineState] using bb.2.2.1
  have prBit := cell.p.1.2.2.1
  have grBit := cell.g.1.2.2.1
  have choices := (alias_nine_four_states _ _ _ _ _ _ _ _ cell modes four).2
  rcases choices with zero | one
  · rw [zero.2] at block
    have profile := four_zero_odd_profile _ _ _ _ _ _ _
      qBit prBit grBit bBit _ _ _ _ _ _ _ _ block
    rcases profile with ⟨_, _, _, _, _, he, _, _, _, _, _, le, rest⟩
    omega
  · rcases one with ⟨_, alternatives⟩
    rcases alternatives with low | high
    · rw [low.2] at block
      exact False.elim (four_nine_odd_impossible _ _ _ _ _ _
        qBit prBit bBit _ _ _ _ _ _ _ _ block)
    · rw [high.2] at block
      exact False.elim (four_fourteen_odd_impossible _ _ _ _ _ _
        qBit prBit bBit _ _ _ _ _ _ _ _ block)

/-- The SAME actual cut11 terminal witnesses supply this base automatically.
This is not an arbitrary-length residue theorem. -/
theorem actual_completed_four_short_terminal
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (given : CompletedAliasExitAt n parity states labels flags)
    (four : (labels 10).e = 4) (boundary : n = 11)
    (hCenter gCenter : Nat) (last : LastFour)
    (block : OddCenterBlock (states n) (states (n + 1)) (states (n + 2))
      (labels n) hCenter gCenter last (flags n) (flags (n + 2))) :
    CompletedAliasExitAt n parity states labels flags ∧
      (2 * (labels 10).e + 2 * (labels n).e + 2 * last.e) % 3 = 1 := by
  subst n
  have result := alias_four_odd_mass _ _ _ _ _ _ _ _ _ _ _
    given.relative.cell given.relative.modes four _ _ _ _ _ block
  exact ⟨given, result.2.2⟩

end Direct196Nongrowth.KFourAliasFourTerminalPorts
