import P196.Direct196Nongrowth.KFourCompletedGammaZeroTransfer

/-!
The complete next-cell relation at the SAME FourteenAliasState.
Both P/G entry bits, every outgoing reflected bit, and both B9/D9-or0
aliases remain literal. Both true terminal parities are rejected at that
entry. Every interior successor has E9, so the original suffix residue is
transferred without change to the exact typed next control.

This does not prove the residue value at that next control. There is no
pumping, shifted actual caller, or new reachability assumption.
SOURCE_ONLY_UNCOMPILED. No graph enumeration, search, compiler/native
execution, or parent-checker replay. cell_data is a literal private donor.
-/
namespace Direct196Nongrowth.KFourFourteenAliasNineTransfer

open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourCompletedControlResidue
open Direct196Nongrowth.KFourCompletedGammaZeroTransfer

set_option autoImplicit false
set_option Elab.async false

private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

/-- pRef/gRef are the old genuine bits; ww/pp/gg are the new ones. -/
def AliasNineState (pRef gRef ww pp gg bRef : Nat) : NineControl :=
  ⟨⟨1, 0, ww, Int.ofNat (5 + gRef + 2 * pRef + ww), true⟩,
    ⟨0, 1, pRef, -1, true⟩,
    ⟨0, 1, 1 - pRef, -1, true⟩,
    ⟨1, pRef, pp, Int.ofNat (2 + 4 * gRef + pp - pRef), true⟩,
    ⟨0, 0, gRef, -1, true⟩,
    ⟨1, gRef, gg, Int.ofNat (4 + gg - gRef), true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩,
    ⟨0, 1, bRef, -1, true⟩⟩

structure AliasNineStepAt (pRef gRef bRef : Nat)
    (x : NineLabels) (next : NineControl) : Prop where
  cell : NineCell (FourteenAliasState pRef gRef bRef) x next
  source_bits : pRef ≤ 1 ∧ gRef ≤ 1 ∧ bRef ≤ 1
  coefficients :
    x.w = 5 + gRef + 2 * pRef ∧ x.v = 15 + gRef + 2 * pRef ∧
    x.u = 10 + 2 * gRef + 5 * pRef ∧ x.p = 2 + 4 * gRef + 9 * pRef ∧
    x.h = 2 + 4 * gRef ∧ x.g = 4 + 9 * gRef ∧
    x.e = 9 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 9 * (1 - bRef)
  reflected :
    next.v.high = pRef ∧ next.u.high = 1 - pRef ∧
    next.h.high = gRef ∧ next.e.high = 0 ∧
    next.a.high = 0 ∧ next.b.high = bRef
  free_bits : next.w.high ≤ 1 ∧ next.p.high ≤ 1 ∧ next.g.high ≤ 1
  successor :
    next = AliasNineState pRef gRef next.w.high next.p.high next.g.high bRef
  pair_mass : 2 * x.e = 18 ∧ (2 * x.e) % 3 = 0

theorem fourteen_alias_step
    (pRef gRef bRef : Nat)
    (pBit : pRef ≤ 1) (gBit : gRef ≤ 1) (bBit : bRef ≤ 1)
    (x : NineLabels) (next : NineControl)
    (cell : NineCell (FourteenAliasState pRef gRef bRef) x next) :
    AliasNineStepAt pRef gRef bRef x next := by
  obtain ⟨wBound, wBit, wReflected, wEmit, wLow⟩ := cell_data _ _ _ _ cell.w
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ cell.v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ cell.u
  obtain ⟨pBound, prBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ cell.p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ cell.h
  obtain ⟨gBound, grBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ cell.g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ cell.e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ cell.a
  obtain ⟨bBound, brBit, bReflected, bEmit, bLow⟩ := cell_data _ _ _ _ cell.b
  have dLow := cell.low
  simp [FourteenAliasState, emit] at wReflected wEmit wLow vReflected vEmit vLow
    uReflected uEmit uLow pReflected pEmit pLow hReflected hEmit hLow
    gReflected gEmit gLow eReflected eEmit eLow aReflected aEmit aLow
    bReflected bEmit bLow
  have selected :
      x.w = 5 + gRef + 2 * pRef ∧ x.v = 15 + gRef + 2 * pRef ∧
      x.u = 10 + 2 * gRef + 5 * pRef ∧ x.p = 2 + 4 * gRef + 9 * pRef ∧
      x.h = 2 + 4 * gRef ∧ x.g = 4 + 9 * gRef ∧
      x.e = 9 ∧ x.a = 9 ∧ x.b = 9 ∧ x.d = 9 * (1 - bRef) ∧
      next.v.high = pRef ∧ next.u.high = 1 - pRef ∧
      next.h.high = gRef ∧ next.e.high = 0 ∧
      next.a.high = 0 ∧ next.b.high = bRef := by omega
  rcases selected with ⟨hw, hv, hu, hp, hh, hg, he, ha, hb, hd,
    bv, bu, bh, be, ba, bb⟩
  have wl : (5 + gRef + 2 * pRef + 1) / 10 = 0 := by omega
  have wm : (5 + gRef + 2 * pRef + next.w.high) % 10 =
      5 + gRef + 2 * pRef + next.w.high := by omega
  have vl : (15 + gRef + 2 * pRef) / 10 = 1 := by omega
  have ul : (10 + 2 * gRef + 5 * pRef + 1) / 10 = 1 := by omega
  have pl : (2 + 4 * gRef + 9 * pRef) / 10 = pRef := by omega
  have pm : (2 + 4 * gRef + 9 * pRef + next.p.high) % 10 =
      2 + 4 * gRef + next.p.high - pRef := by omega
  have hl : (2 + 4 * gRef) / 10 = 0 := by omega
  have gl : (4 + 9 * gRef) / 10 = gRef := by omega
  have gm : (4 + 9 * gRef + next.g.high) % 10 =
      4 + next.g.high - gRef := by omega
  have sw := cell.w.1.2.2.2.2
  have sv := cell.v.1.2.2.2.2
  have su := cell.u.1.2.2.2.2
  have sp := cell.p.1.2.2.2.2
  have sh := cell.h.1.2.2.2.2
  have sg := cell.g.1.2.2.2.2
  have se := cell.e.1.2.2.2.2
  have sa := cell.a.1.2.2.2.2
  have sb := cell.b.1.2.2.2.2
  simp [FourteenAliasState, nextState, hw, hv, hu, hp, hh, hg, he, ha, hb,
    bv, bu, bh, be, ba, bb, wl, wm, vl, ul, pl, pm, hl, gl, gm]
    at sw sv su sp sh sg se sa sb
  have state :
      next = AliasNineState pRef gRef next.w.high next.p.high next.g.high bRef := by
    cases next
    simp only [AliasNineState, NineControl.mk.injEq]
    exact ⟨sw, sv, su, sp, sh, sg, se, sa, sb⟩
  exact ⟨cell, ⟨pBit, gBit, bBit⟩,
    ⟨hw, hv, hu, hp, hh, hg, he, ha, hb, hd⟩,
    ⟨bv, bu, bh, be, ba, bb⟩, ⟨wBit, prBit, grBit⟩, state,
    ⟨by omega, by omega⟩⟩

theorem fourteen_alias_even_impossible
    (pRef gRef bRef : Nat) (next : NineControl) (x : NineLabels)
    (center : LastFour) (before after : HighFlags)
    (block : EvenCenterBlock (FourteenAliasState pRef gRef bRef)
      next x center before after) : False := by
  simpa [FourteenAliasState, TerminalLink, Terminal] using block.w_end

theorem fourteen_alias_odd_impossible
    (pRef gRef bRef : Nat)
    (pBit : pRef ≤ 1) (gBit : gRef ≤ 1) (bBit : bRef ≤ 1)
    (next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock (FourteenAliasState pRef gRef bRef)
      next lastState x hCenter gCenter last before after) : False := by
  have wEnd := block.w_end
  simp [FourteenAliasState, TerminalLink, Terminal, terminalExtra, terminalCenter]
    at wEnd
  obtain ⟨vBound, vBit, vReflected, vEmit, vLow⟩ := cell_data _ _ _ _ block.pair_v
  obtain ⟨uBound, uBit, uReflected, uEmit, uLow⟩ := cell_data _ _ _ _ block.pair_u
  obtain ⟨pBound, prBit, pReflected, pEmit, pLow⟩ := cell_data _ _ _ _ block.pair_p
  obtain ⟨hBound, hBit, hReflected, hEmit, hLow⟩ := cell_data _ _ _ _ block.pair_h
  obtain ⟨gBound, grBit, gReflected, gEmit, gLow⟩ := cell_data _ _ _ _ block.pair_g
  obtain ⟨eBound, eBit, eReflected, eEmit, eLow⟩ := cell_data _ _ _ _ block.pair_e
  obtain ⟨aBound, aBit, aReflected, aEmit, aLow⟩ := cell_data _ _ _ _ block.pair_a
  simp [FourteenAliasState, emit] at vReflected vEmit vLow uReflected uEmit uLow
    pReflected pEmit pLow hReflected hEmit hLow gReflected gEmit gLow
    eReflected eEmit eLow aReflected aEmit aLow
  have vEnd := block.v_end
  have uEnd := block.u_end
  have pEnd := block.p_end
  rw [block.pair_v.1.2.2.2.2] at vEnd
  rw [block.pair_u.1.2.2.2.2] at uEnd
  rw [block.pair_p.1.2.2.2.2] at pEnd
  simp [FourteenAliasState, TerminalLink, Terminal, terminalExtra, terminalCenter,
    nextState] at vEnd uEnd pEnd
  have pModes : x.p = 0 ∨ x.p = 8 ∨ x.p = 16 := by omega
  rcases pModes with zero | eight | sixteen
  · omega
  · omega
  · omega

/-- The existing Foundation shift identity supplies the only sum rewrite.
The new information is the actual E9 coefficient from fourteen_alias_step. -/
private theorem nine_suffix_residue
    (labels : Nat → NineLabels) (i n terminalContribution : Nat)
    (room : i < n) (nine : (labels i).e = 9) :
    (2 * DecimalMass.wordSum (fun offset => (labels (i + offset)).e)
      (n - i + 1) + terminalContribution) % 3 =
    (2 * DecimalMass.wordSum (fun offset => (labels (i + 1 + offset)).e)
      (n - (i + 1) + 1) + terminalContribution) % 3 := by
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
  simp only [Nat.add_zero, nine] at split
  rw [split]
  omega

structure AliasNineTransferAt
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) (i pRef gRef bRef : Nat) : Prop where
  trace : ResidualTrace n parity states labels flags
  entry : states i = FourteenAliasState pRef gRef bRef
  domain : 3 ≤ i ∧ i < n
  transfer : AliasNineStepAt pRef gRef bRef (labels i) (states (i + 1))
  residue_transfer : ∀ terminalContribution : Nat,
    (2 * DecimalMass.wordSum (fun offset => (labels (i + offset)).e)
      (n - i + 1) + terminalContribution) % 3 =
    (2 * DecimalMass.wordSum (fun offset => (labels (i + 1 + offset)).e)
      (n - (i + 1) + 1) + terminalContribution) % 3

/-- Uniform in the original continuation length and index. Entry bits and
strict room are supplied by the SAME trace, not by a replacement path. -/
theorem residual_fourteen_alias_transfer
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (i : Nat) (lower : 3 ≤ i) (atOrBefore : i ≤ n)
    (pRef gRef bRef : Nat)
    (entry : states i = FourteenAliasState pRef gRef bRef) :
    AliasNineTransferAt n parity states labels flags i pRef gRef bRef := by
  have bounded := trace.bounded i lower (by omega)
  rw [entry] at bounded
  rcases bounded with ⟨wBounds, vBounds, uBounds, pBounds, hBounds, gBounds,
    eBounds, aBounds, bBounds⟩
  have pBit : pRef ≤ 1 := by simpa [FourteenAliasState] using pBounds.2.2.1
  have gBit : gRef ≤ 1 := by simpa [FourteenAliasState] using gBounds.2.2.1
  have bBit : bRef ≤ 1 := by simpa [FourteenAliasState] using bBounds.2.2.1
  have room : i < n := by
    apply Classical.byContradiction
    intro failure
    have equality : n = i := by omega
    subst n
    cases parity with
    | even =>
      obtain ⟨center, block⟩ := trace.terminal
      rw [entry] at block
      exact fourteen_alias_even_impossible pRef gRef bRef _ _ _ _ _ block
    | odd =>
      obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
      rw [entry] at block
      exact fourteen_alias_odd_impossible pRef gRef bRef pBit gBit bBit
        _ _ _ _ _ _ _ _ block
  have cell := (trace.steps i lower room).1
  rw [entry] at cell
  have supplied := fourteen_alias_step pRef gRef bRef pBit gBit bBit
    (labels i) (states (i + 1)) cell
  have nine := supplied.coefficients.2.2.2.2.2.2.1
  refine ⟨trace, entry, ⟨lower, room⟩, supplied, ?_⟩
  intro terminalContribution
  exact nine_suffix_residue labels i n terminalContribution room nine

/-- The entire71b0 supplied tuple stays first, including the selected aliases. -/
structure CompletedAliasNineAt
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) : Prop where
  retained :
    CompletedGammaZeroAt n parity states labels flags ∧
      (states 7).p.high = 0 ∧ (states 7).a.high = 0 ∧
      FourteenAliasStepAt (states 7).w.high (states 8).w.high
        (states 8).p.high (states 8).b.high (labels 8) (states 9) ∧
      9 ≤ n ∧
      2 * (labels 5).e + 2 * (labels 6).e + 2 * (labels 7).e +
        2 * (labels 8).e = 88
  relative :
    AliasNineTransferAt n parity states labels flags 9
      (states 9).p.high (states 9).g.high (states 8).b.high
  accumulated_pair_mass :
    2 * (labels 5).e + 2 * (labels 6).e + 2 * (labels 7).e +
      2 * (labels 8).e + 2 * (labels 9).e = 106

theorem actual_completed_alias_nine
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (given : CompletedGammaZeroAt n parity states labels flags)
    (bpZero : (states 7).p.high = 0)
    (alphaZero : (states 7).a.high = 0) :
    CompletedAliasNineAt n parity states labels flags := by
  have parent := actual_completed_gamma_zero_alias n parity states labels flags
    given bpZero alphaZero
  have aliasProfile := parent.2.2.2.1
  have room := parent.2.2.2.2.1
  have entry := aliasProfile.successor
  have supplied := residual_fourteen_alias_transfer n parity states labels flags
    given.retained.1 9 (by omega) room _ _ _ entry
  have previousMass := parent.2.2.2.2.2
  have addedMass := supplied.transfer.pair_mass.1
  exact ⟨parent, supplied, by omega⟩

/-- The next unresolved port is AliasNineState at the SAME cut10.
The exact E9 transfer preserves the residue1 suffix requirement.
This proposition is a goal definition, not a proved universal filter. -/
def AliasNineSuffixResidueNeeded : Prop :=
  ∀ (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags),
    CompletedAliasNineAt n parity states labels flags →
    match parity with
    | .even =>
      ∀ center : LastFour,
        EvenCenterBlock (states n) (states (n + 1)) (labels n) center
          (flags n) (flags (n + 2)) →
        (2 * DecimalMass.wordSum (fun offset => (labels (10 + offset)).e)
          (n - 10 + 1) + center.e) % 3 = 1
    | .odd =>
      ∀ (hCenter gCenter : Nat) (last : LastFour),
        OddCenterBlock (states n) (states (n + 1)) (states (n + 2))
          (labels n) hCenter gCenter last (flags n) (flags (n + 2)) →
        (2 * DecimalMass.wordSum (fun offset => (labels (10 + offset)).e)
          (n - 10 + 1) + 2 * last.e) % 3 = 1

end Direct196Nongrowth.KFourFourteenAliasNineTransfer
