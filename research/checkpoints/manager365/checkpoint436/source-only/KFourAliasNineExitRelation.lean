import P196.Direct196Nongrowth.KFourFourteenAliasNineTransfer

/-!
The SAME AliasNineState has only E4/E9 at its next original pair.
Both true terminal parities are excluded at that entry. E4 contributes8
and changes a residue1 suffix requirement to2; E9 contributes18 and
preserves it. Both G9/H9-or14 aliases and all original ports remain.
No arbitrary-suffix or original K4 exclusion is claimed.
SOURCE_ONLY_UNCOMPILED. No search, transition generation, compiler/native
execution, or parent replay. cell_data is the literal71b0 private donor.
-/
namespace Direct196Nongrowth.KFourAliasNineExitRelation

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourCompletedGammaZeroTransfer
open Direct196Nongrowth.KFourFourteenAliasNineTransfer

set_option autoImplicit false
set_option Elab.async false

private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

structure AliasNinePairViewAt (s : NineControl) (x : NineLabels)
    (next : NineControl) : Prop where
  p : OriginalCell s.p x.p next.p x.h
  h : OriginalCell s.h x.h next.h x.g
  g : OriginalCell s.g x.g next.g x.e
  e : OriginalCell s.e x.e next.e x.a
  a : OriginalCell s.a x.a next.a x.b
  b : OriginalCell s.b x.b next.b x.d
  low : x.d ≤ 9

structure AliasNinePairModesAt (pRef gRef ww pp gg bRef : Nat)
    (x : NineLabels) (next : NineControl) : Prop where
  bounded : NineBounds (AliasNineState pRef gRef ww pp gg bRef)
  cells : AliasNinePairViewAt (AliasNineState pRef gRef ww pp gg bRef) x next
  e_modes : x.e = 4 ∨ x.e = 9
  common :
    x.a = 9 ∧ x.b = 9 ∧ x.d = 9 * (1 - bRef) ∧
    next.e.high = 0 ∧ next.a.high = 0 ∧ next.b.high = bRef ∧
    next.a.low = 1 ∧ next.b.low = 1
  nine : x.e = 9 →
    gRef + gg ≤ 1 ∧ x.p = 5 * gg + 6 * gRef + 9 * pp ∧
    x.h = 2 + 5 * gg + 10 * gRef ∧ x.g = 5 + 9 * gg ∧
    next.h.high = 1 - gg ∧ next.h.low = gRef ∧
    next.g.low = gg ∧ next.p.low = pp ∧ next.e.low = 1 ∧
    (pp = 1 ∧ gRef = 0 ∧ gg = 0 → pRef = 1 ∧ next.p.high = 1)
  four : x.e = 4 →
    gRef = 1 ∧ next.g.low = gg ∧ next.p.low = pp ∧ next.e.low = 0 ∧
    ((gg = 0 ∧ x.p = 4 + 9 * pp ∧ x.h = 10 ∧ x.g = 0 ∧
      next.h.high = 0 ∧ next.h.low = 1) ∨
     (gg = 1 ∧ x.g = 9 ∧ next.h.high = 1 ∧ next.g.high = 1 ∧
      ((x.p = 3 + 9 * pp ∧ x.h = 9 ∧ next.h.low = 0) ∨
       (x.p = 8 + 9 * pp ∧ x.h = 14 ∧ next.h.low = 1))))

private theorem alias_nine_pair_modes
    (pRef gRef ww pp gg bRef : Nat) (x : NineLabels) (next : NineControl)
    (bounded : NineBounds (AliasNineState pRef gRef ww pp gg bRef))
    (cells : AliasNinePairViewAt (AliasNineState pRef gRef ww pp gg bRef) x next) :
    AliasNinePairModesAt pRef gRef ww pp gg bRef x next := by
  rcases bounded with ⟨wBounds, vBounds, uBounds, pBounds, hBounds, gBounds,
    eBounds, aBounds, bBounds⟩
  have pBit : pRef ≤ 1 := by simpa [AliasNineState] using vBounds.2.2.1
  have gBit : gRef ≤ 1 := by simpa [AliasNineState] using hBounds.2.2.1
  have qBit : pp ≤ 1 := by simpa [AliasNineState] using pBounds.2.2.1
  have rBit : gg ≤ 1 := by simpa [AliasNineState] using gBounds.2.2.1
  have bBit : bRef ≤ 1 := by simpa [AliasNineState] using bBounds.2.2.1
  obtain ⟨pBound, prBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cells.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cells.h
  obtain ⟨gBound, grBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cells.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cells.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cells.a
  obtain ⟨bBound, brBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cells.b
  have dLow := cells.low
  simp [AliasNineState, emit] at pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  have modes : x.e = 4 ∨ x.e = 9 := by omega
  have common :
      x.a = 9 ∧ x.b = 9 ∧ x.d = 9 * (1 - bRef) ∧
      next.e.high = 0 ∧ next.a.high = 0 ∧ next.b.high = bRef ∧
      next.a.low = 1 ∧ next.b.low = 1 := by omega
  refine ⟨⟨wBounds, vBounds, uBounds, pBounds, hBounds, gBounds,
      eBounds, aBounds, bBounds⟩, cells, modes, common, ?_, ?_⟩
  · intro nine
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro neutral
      rcases neutral with ⟨qOne, gZero, rZero⟩
      omega
  · intro four
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem original_alias_nine_pair_modes
    (pRef gRef ww pp gg bRef : Nat) (x : NineLabels) (next : NineControl)
    (bounded : NineBounds (AliasNineState pRef gRef ww pp gg bRef))
    (cell : NineCell (AliasNineState pRef gRef ww pp gg bRef) x next) :
    NineCell (AliasNineState pRef gRef ww pp gg bRef) x next ∧
      AliasNinePairModesAt pRef gRef ww pp gg bRef x next := by
  exact ⟨cell, alias_nine_pair_modes pRef gRef ww pp gg bRef x next bounded
    ⟨cell.p, cell.h, cell.g, cell.e, cell.a, cell.b, cell.low⟩⟩


/-- The genuine W/V/U center chain rejects an even endpoint. -/
theorem alias_nine_even_impossible
    (pRef gRef ww pp gg bRef : Nat)
    (bounded : NineBounds (AliasNineState pRef gRef ww pp gg bRef))
    (next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock (AliasNineState pRef gRef ww pp gg bRef)
      next x center before after) : False := by
  rcases bounded with ⟨wBounds, vBounds, uBounds, pBounds, hBounds, gBounds,
    eBounds, aBounds, bBounds⟩
  have pBit : pRef ≤ 1 := by simpa [AliasNineState] using vBounds.2.2.1
  have gBit : gRef ≤ 1 := by simpa [AliasNineState] using hBounds.2.2.1
  have wEnd := block.w_end
  have vEnd := block.v_end
  have uEnd := block.u_end
  simp [AliasNineState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at wEnd vEnd uEnd
  omega

/-- E9 violates the genuine H center. For E4 the genuine E-extra is5 or9,
which forces A-extra at least10 against the SAME reflected0 quotient. -/
theorem alias_nine_odd_impossible
    (pRef gRef ww pp gg bRef : Nat)
    (bounded : NineBounds (AliasNineState pRef gRef ww pp gg bRef))
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (AliasNineState pRef gRef ww pp gg bRef)
      next lastState x hCenter gCenter last before after) : False := by
  have modes := alias_nine_pair_modes pRef gRef ww pp gg bRef x next bounded
    ⟨block.pair_p, block.pair_h, block.pair_g, block.pair_e,
      block.pair_a, block.pair_b, block.d_pair_low⟩
  rcases bounded with ⟨wBounds, vBounds, uBounds, pBounds, hBounds, gBounds,
    eBounds, aBounds, bBounds⟩
  have pBit : pRef ≤ 1 := by simpa [AliasNineState] using vBounds.2.2.1
  have gBit : gRef ≤ 1 := by simpa [AliasNineState] using hBounds.2.2.1
  have wBit : ww ≤ 1 := by simpa [AliasNineState] using wBounds.2.2.1
  have qBit : pp ≤ 1 := by simpa [AliasNineState] using pBounds.2.2.1
  have rBit : gg ≤ 1 := by simpa [AliasNineState] using gBounds.2.2.1
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ block.pair_v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ block.pair_u
  obtain ⟨pBound, prBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, grBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  simp [AliasNineState, emit] at vReflected vEmit vLow uReflected uEmit uLow
    pReflected pEmit pLow hReflected hEmit hLow gReflected gEmit gLow
  have wEnd := block.w_end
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
  simp [AliasNineState, TerminalLink, Terminal, terminalExtra, terminalCenter,
    nextState] at wEnd vEnd uEnd pEnd hEnd gEnd
  have four : x.e = 4 := by
    rcases modes.e_modes with four | nine
    · exact four
    · rcases modes.nine nine with
        ⟨sumBits, hp, hh, hg, bh, hl, gl, pl, el, neutral⟩
      omega
  rcases modes.four four with ⟨gOne, gl, pl, el, branches⟩
  have extra : last.e = 5 ∨ last.e = 9 := by
    rcases branches with zero | one
    · rcases zero with ⟨rZero, hp, hh, hg, bh, hl⟩
      omega
    · rcases one with ⟨rOne, hg, bh, bg, alternatives⟩
      rcases alternatives with low | high
      · rcases low with ⟨hp, hh, hl⟩
        omega
      · rcases high with ⟨hp, hh, hl⟩
        omega
  obtain ⟨eeBound, eeBit, eeReflected, eeEmit, eeLow⟩ :=
    cell_data _ _ _ _ block.extra_e
  obtain ⟨aeBound, aeBit, aeReflected, aeEmit, aeLow⟩ :=
    cell_data _ _ _ _ block.extra_a
  have eOverflow : next.e.overflow = 0 := by
    rw [block.pair_e.1.2.2.2.2]
    rfl
  rcases modes.common with ⟨ha, hb, hd, be, ba, bb, al, bl⟩
  simp [emit, eOverflow, el, be] at eeEmit eeReflected
  rw [ba] at aeReflected
  rcases extra with five | nine <;> omega


private theorem alias_pair_sum_split
    (labels : Nat → NineLabels) (i n terminalContribution : Nat) (room : i < n) :
    2 * DecimalMass.wordSum (fun offset => (labels (i + offset)).e)
        (n - i + 1) + terminalContribution =
      2 * (labels i).e +
        (2 * DecimalMass.wordSum (fun offset => (labels (i + 1 + offset)).e)
          (n - (i + 1) + 1) + terminalContribution) := by
  have length : n - i = n - (i + 1) + 1 := by omega
  have tail :
      DecimalMass.wordSum (fun offset => (labels (i + (offset + 1))).e) (n - i) =
      DecimalMass.wordSum (fun offset => (labels (i + 1 + offset)).e)
        (n - (i + 1) + 1) := by
    rw [length]
    apply DecimalMass.wordSum_congr
    intro offset _
    have index : i + (offset + 1) = i + 1 + offset := by omega
    rw [index]
  have split := DecimalMass.wordSum_shift
    (fun offset => (labels (i + offset)).e) (n - i)
  rw [tail] at split
  simp only [Nat.add_zero] at split
  rw [split]
  omega

/-- This is a relative within-row transfer, not a closed continuation class. -/
structure AliasNineExitAt
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) (i pRef gRef ww pp gg bRef : Nat) : Prop where
  trace : ResidualTrace n parity states labels flags
  entry : states i = AliasNineState pRef gRef ww pp gg bRef
  domain : 3 ≤ i ∧ i < n
  cell : NineCell (AliasNineState pRef gRef ww pp gg bRef)
    (labels i) (states (i + 1))
  modes : AliasNinePairModesAt pRef gRef ww pp gg bRef
    (labels i) (states (i + 1))
  progress : n - (i + 1) < n - i
  four_residue : (labels i).e = 4 → ∀ terminalContribution : Nat,
    ((2 * DecimalMass.wordSum (fun offset => (labels (i + offset)).e)
        (n - i + 1) + terminalContribution) % 3 = 1 ↔
      (2 * DecimalMass.wordSum (fun offset => (labels (i + 1 + offset)).e)
        (n - (i + 1) + 1) + terminalContribution) % 3 = 2)
  nine_residue : (labels i).e = 9 → ∀ terminalContribution : Nat,
    ((2 * DecimalMass.wordSum (fun offset => (labels (i + offset)).e)
        (n - i + 1) + terminalContribution) % 3 = 1 ↔
      (2 * DecimalMass.wordSum (fun offset => (labels (i + 1 + offset)).e)
        (n - (i + 1) + 1) + terminalContribution) % 3 = 1)

theorem residual_alias_nine_exit
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (i : Nat) (lower : 3 ≤ i) (atOrBefore : i ≤ n)
    (pRef gRef ww pp gg bRef : Nat)
    (entry : states i = AliasNineState pRef gRef ww pp gg bRef) :
    AliasNineExitAt n parity states labels flags i pRef gRef ww pp gg bRef := by
  have bounded := trace.bounded i lower (by omega)
  rw [entry] at bounded
  have room : i < n := by
    apply Classical.byContradiction
    intro failure
    have equality : n = i := by omega
    subst n
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rw [entry] at block
      exact alias_nine_even_impossible pRef gRef ww pp gg bRef bounded
        _ _ _ _ _ block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rw [entry] at block
      exact alias_nine_odd_impossible pRef gRef ww pp gg bRef bounded
        _ _ _ _ _ _ _ _ block
  have cell := (trace.steps i lower room).1
  rw [entry] at cell
  have supplied := original_alias_nine_pair_modes pRef gRef ww pp gg bRef
    (labels i) (states (i + 1)) bounded cell
  refine ⟨trace, entry, ⟨lower, room⟩, cell, supplied.2, by omega, ?_, ?_⟩
  · intro four terminalContribution
    rw [alias_pair_sum_split labels i n terminalContribution room, four]
    omega
  · intro nine terminalContribution
    rw [alias_pair_sum_split labels i n terminalContribution room, nine]
    omega

structure CompletedAliasExitAt
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) : Prop where
  retained : CompletedAliasNineAt n parity states labels flags
  relative : AliasNineExitAt n parity states labels flags 10
    (states 9).p.high (states 9).g.high (states 10).w.high
    (states 10).p.high (states 10).g.high (states 8).b.high

theorem actual_completed_alias_exit
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (given : CompletedAliasNineAt n parity states labels flags) :
    CompletedAliasExitAt n parity states labels flags := by
  have supplied := given.relative.transfer
  have room := given.relative.domain.2
  have entry := supplied.successor
  exact ⟨given, residual_alias_nine_exit n parity states labels flags
    given.relative.trace 10 (by omega) (by omega) _ _ _ _ _ _ entry⟩

end Direct196Nongrowth.KFourAliasNineExitRelation
