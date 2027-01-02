import P196.Direct196Nongrowth.KFourNineMapTerminalBirth

/-!
First-high E terminal pairs on the same original residual trace.
The sealed terminal-birth supplier supplies both unset ordinary carries.
The full genuine parity blocks are retained. Both G ordinary/delay choices
and coefficient9 aliases remain explicit. This is a necessary-profile
refinement, not a global exclusion. SOURCE_ONLY_UNCOMPILED.
The two private flat completion helpers below are literal 26066 donors.
-/
namespace Direct196Nongrowth.KFourNineMapTerminalHighBirth

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapTerminalBirth

set_option autoImplicit false
set_option Elab.async false

private theorem flat_pair_center_equations
    (s next : State) (first last output centerOutput : Nat)
    (flat : s.overflow = 0) (pair : OriginalCell s first next output)
    (center : TerminalLink next (some last) none (some centerOutput)) :
    next.low = (first + s.low) / 10 ∧
    next.high = (last + next.low) / 10 ∧
    s.high = (first + next.high) / 10 ∧
    output = (first + s.low) % 10 + (first + next.high) % 10 ∧
    centerOutput = 2 * ((last + next.low) % 10) := by
  have nextLow := congrArg State.low pair.1.2.2.2.2
  change next.low = (first + s.low) / 10 at nextLow
  have nextFlat : next.overflow = 0 := by
    simpa [nextState, flat] using congrArg State.overflow pair.1.2.2.2.2
  have centerEquation : 2 * ((last + next.low) % 10) = centerOutput := by
    simpa [terminalCenter, nextFlat] using center.2.2
  exact ⟨nextLow, center.1.2.2.2.symm, pair.1.2.2.2.1.symm,
    by simpa [emit, flat] using pair.2.symm, centerEquation.symm⟩

private theorem flat_pair_extra_equations
    (s next final : State) (first last output lastOutput : Nat)
    (flat : s.overflow = 0) (pair : OriginalCell s first next output)
    (extra : OriginalCell next last final lastOutput)
    (center : TerminalLink final none none none) :
    next.low = (first + s.low) / 10 ∧
    final.low = (last + next.low) / 10 ∧
    final.high = final.low ∧
    next.high = (last + final.high) / 10 ∧
    s.high = (first + next.high) / 10 ∧
    output = (first + s.low) % 10 + (first + next.high) % 10 ∧
    lastOutput = (last + next.low) % 10 + (last + final.high) % 10 := by
  have nextLow := congrArg State.low pair.1.2.2.2.2
  change next.low = (first + s.low) / 10 at nextLow
  have finalLow := congrArg State.low extra.1.2.2.2.2
  change final.low = (last + next.low) / 10 at finalLow
  have nextFlat : next.overflow = 0 := by
    simpa [nextState, flat] using congrArg State.overflow pair.1.2.2.2.2
  have finalPorts : final.low = final.high := center.1.2
  exact ⟨nextLow, finalLow, finalPorts.symm, extra.1.2.2.2.1.symm,
    pair.1.2.2.2.1.symm,
    by simpa [emit, flat] using pair.2.symm,
    by simpa [emit, nextFlat] using extra.2.symm⟩

def EvenHighNumbers
    (ep ec ap ac bp bc dp dc beta : Nat) : Prop :=
  (ep = 10 ∧ ec = 4 ∧ ap = 0 ∧ ac = 10 ∧ bp = 1 ∧ bc = 0 ∧
    dp = 2 + beta ∧ dc = 0) ∨
  (ep = 12 ∧ ec = 4 ∧ ap = 4 ∧ ac = 10 ∧ bp = 9 ∧ bc = 0 ∧
    beta = 1 ∧ dp = 9 ∧ dc = 2) ∨
  (ep = 10 ∧ ec = 14 ∧ ap = 1 ∧ ac = 10 ∧ bp = 3 ∧ bc = 0 ∧
    dp = 6 + beta ∧ dc = 0) ∨
  (ep = 12 ∧ ec = 14 ∧ ap = 5 ∧ ac = 10 ∧ bp = 11 ∧ bc = 0 ∧
    dp = 2 + beta ∧ dc = 2) ∨
  (ep = 14 ∧ ec = 14 ∧ ap = 9 ∧ ac = 10 ∧ bp = 9 ∧ bc = 0 ∧
    beta = 1 ∧ dp = 9 ∧ dc = 2) ∨
  (ep = 15 ∧ ec = 12 ∧ ap = 11 ∧ ac = 6 ∧ bp = 2 ∧ bc = 14 ∧
    dp = 5 + beta ∧ dc = 8) ∨
  (ep = 15 ∧ ec = 14 ∧ ap = 11 ∧ ac = 10 ∧ bp = 3 ∧ bc = 2 ∧
    dp = 6 + beta ∧ dc = 4) ∨
  (ep = 17 ∧ ec = 14 ∧ ap = 15 ∧ ac = 10 ∧ bp = 11 ∧ bc = 2 ∧
    dp = 2 + beta ∧ dc = 6) ∨
  (ep = 15 ∧ ec = 16 ∧ ap = 11 ∧ ac = 14 ∧ bp = 3 ∧ bc = 10 ∧
    dp = 7 + beta ∧ dc = 0) ∨
  (ep = 17 ∧ ec = 16 ∧ ap = 15 ∧ ac = 14 ∧ bp = 11 ∧ bc = 10 ∧
    dp = 3 + beta ∧ dc = 2)

structure EvenHighGAt
    (s next : NineControl) (x : NineLabels) (center : LastFour) : Prop where
  original_bounds : FixedStateBounds 1 s.g
  next_delay : next.g.delay = Int.ofNat (center.e / 2)
  upper : x.e ≤ center.e / 2 + 10
  modes :
    (next.g.low = 0 ∧ next.g.high = 0 ∧ s.g.high = 0 ∧
      x.g = center.e / 2 ∧ x.g + s.g.low ≤ 9 ∧
      x.e = x.g + s.g.low + s.g.delay.toNat) ∨
    (next.g.low = 1 ∧ next.g.high = 1 ∧ s.g.high = 1 ∧
      x.g + 1 = center.e / 2 + 10 ∧ 10 ≤ x.g + s.g.low ∧
      x.e + 10 = x.g + s.g.low + s.g.delay.toNat)

theorem even_high_g_completion
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (bounded : NineBounds s)
    (block : EvenCenterBlock s next x center before after) :
    EvenCenterBlock s next x center before after ∧ EvenHighGAt s next x center := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, bg, _be, _ba, _bb⟩
  have gBound := block.pair_g.1.1
  have gLow := bg.2.1
  have nextBit := block.pair_g.1.2.2.1
  have reflected := block.pair_g.1.2.2.2.1
  have step := block.pair_g.1.2.2.2.2
  have nextLow := congrArg State.low step
  change next.g.low = (x.g + s.g.low) / 10 at nextLow
  have nextEnd : next.g.overflow = 1 := by
    simpa [nextState, bg.1] using congrArg State.overflow step
  have nextDelay : next.g.delay = Int.ofNat ((x.g + next.g.high) % 10) := by
    simpa [nextState, bg.1] using congrArg State.delay step
  have endPorts : next.g.low = next.g.high := block.g_end.1.2
  have centerEquation : 2 * ((x.g + next.g.high) % 10) = center.e := by
    simpa [terminalCenter, nextEnd, nextDelay] using block.g_end.2.2
  have emitted : (x.g + s.g.low) % 10 + s.g.delay.toNat = x.e := by
    simpa [emit, bg.1] using block.pair_g.2
  have delayNonnegative : 0 ≤ s.g.delay := by
    rcases bg.2.2.2.2 with flat | growing
    · omega
    · exact growing.2.1
  have delayUpper : s.g.delay.toNat ≤ 9 := by
    rcases bg.2.2.2.2 with flat | growing <;> omega
  have ports : next.g.high = 0 ∨ next.g.high = 1 := by omega
  have modes :
      (next.g.low = 0 ∧ next.g.high = 0 ∧ s.g.high = 0 ∧
        x.g = center.e / 2 ∧ x.g + s.g.low ≤ 9 ∧
        x.e = x.g + s.g.low + s.g.delay.toNat) ∨
      (next.g.low = 1 ∧ next.g.high = 1 ∧ s.g.high = 1 ∧
        x.g + 1 = center.e / 2 + 10 ∧ 10 ≤ x.g + s.g.low ∧
        x.e + 10 = x.g + s.g.low + s.g.delay.toNat) := by
    rcases ports with zero | one
    · exact Or.inl ⟨by omega, zero, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, one, by omega, by omega, by omega, by omega⟩
  refine ⟨block, ⟨bg, ?_, ?_, modes⟩⟩
  · omega
  · rcases modes with zero | one <;> omega

structure EvenHighTerminalAt
    (s next : NineControl) (x : NineLabels) (center : LastFour) : Prop where
  numbers : EvenHighNumbers x.e center.e x.a center.a x.b center.b
    x.d center.d s.b.low
  e_entry : s.e.low = 0 ∧ s.e.high = 1
  e_next : next.e.low = 1 ∧ next.e.high = center.e / 10
  a_entry_low : s.a.low = 0
  a_next : next.a.low = x.a / 10 ∧
    next.a.high = (center.a + next.a.low) / 10
  a_reflected : s.a.high = (x.a + next.a.high) / 10
  b_next : next.b.low = (x.b + s.b.low) / 10 ∧
    next.b.high = (center.b + next.b.low) / 10
  b_reflected : s.b.high = (x.b + next.b.high) / 10
  g_complete : EvenHighGAt s next x center

theorem even_high_terminal_profile
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (bounded : NineBounds s)
    (block : EvenCenterBlock s next x center before after)
    (eLow : s.e.low = 0) (aLow : s.a.low = 0)
    (eHigh : 10 ≤ x.e) (aBorn : 10 ≤ x.a ∨ 10 ≤ center.a) :
    EvenCenterBlock s next x center before after ∧
      EvenHighTerminalAt s next x center := by
  have gComplete := (even_high_g_completion _ _ _ _ _ _ bounded block).2
  have gUpper := gComplete.upper
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, be, ba, bb⟩
  obtain ⟨el, eh, er, ea, ec⟩ := flat_pair_center_equations
    s.e next.e x.e center.e x.a center.a be.1 block.pair_e block.e_end
  obtain ⟨al, ah, ar, ab, ac⟩ := flat_pair_center_equations
    s.a next.a x.a center.a x.b center.b ba.1 block.pair_a block.a_end
  obtain ⟨bl, bh, br, bd, bc⟩ := flat_pair_center_equations
    s.b next.b x.b center.b x.d center.d bb.1 block.pair_b block.b_end
  have ePairBound := block.pair_e.1.1
  have aPairBound := block.pair_a.1.1
  have bPairBound := block.pair_b.1.1
  have eNextBit := block.pair_e.1.2.2.1
  have aNextBit := block.pair_a.1.2.2.1
  have bNextBit := block.pair_b.1.2.2.1
  have eCenterBound : center.e ≤ 18 := block.e_end.1.2.1
  have eCenterEven : center.e % 2 = 0 := block.e_end.1.2.2.1
  have aCenterBound : center.a ≤ 18 := block.a_end.1.2.1
  have bCenterBound : center.b ≤ 18 := block.b_end.1.2.1
  have bBit := bb.2.1
  have dPair := block.d_pair_low
  have dCenter := block.d_center_low
  have eNextOne : next.e.low = 1 := by omega
  have numbers : EvenHighNumbers x.e center.e x.a center.a x.b center.b
      x.d center.d s.b.low := by
    unfold EvenHighNumbers
    by_cases aHigh : 10 ≤ x.a
    · have centers : center.e = 12 ∨ center.e = 14 ∨ center.e = 16 := by omega
      rcases centers with twelve | fourteen | sixteen <;> omega
    · have centers : center.e = 4 ∨ center.e = 14 := by omega
      rcases centers with four | fourteen <;> omega
  exact ⟨block, {
    numbers := numbers
    e_entry := ⟨eLow, by omega⟩
    e_next := ⟨eNextOne, by omega⟩
    a_entry_low := aLow
    a_next := ⟨by omega, ah⟩
    a_reflected := ar
    b_next := ⟨bl, bh⟩
    b_reflected := br
    g_complete := gComplete
  }⟩

def OddHighNumbers (ep lastE beta : Nat) : Prop :=
  (ep = 10 ∧ (lastE = 5 ∨ lastE = 7 ∨ lastE = 14 ∨ lastE = 17)) ∨
  (ep = 12 ∧
    ((lastE = 5 ∧ beta = 1) ∨ lastE = 7 ∨ lastE = 14 ∨ lastE = 16 ∨ lastE = 17)) ∨
  (ep = 13 ∧ (lastE = 5 ∨ lastE = 7)) ∨
  (ep = 14 ∧
    (((lastE = 14 ∨ lastE = 16) ∧ beta = 1) ∨ lastE = 17)) ∨
  (ep = 15 ∧
    (lastE = 0 ∨ lastE = 2 ∨ lastE = 4 ∨ lastE = 5 ∨ lastE = 7 ∨
     lastE = 9 ∨ lastE = 12 ∨ lastE = 14 ∨ lastE = 16 ∨ lastE = 17)) ∨
  (ep = 16 ∧ (lastE = 0 ∨ (lastE = 2 ∧ beta = 0))) ∨
  (ep = 17 ∧
    ((lastE = 4 ∧ beta = 1) ∨ lastE = 7 ∨ lastE = 9 ∨ lastE = 11 ∨
     lastE = 12 ∨ lastE = 14 ∨ lastE = 16)) ∨
  (ep = 18 ∧
    (lastE = 0 ∨ lastE = 2 ∨ lastE = 4 ∨ lastE = 9 ∨
     ((lastE = 11 ∨ lastE = 12) ∧ beta = 0)))

structure OddHighGAt
    (s next : NineControl) (x : NineLabels) (gCenter lastE : Nat) : Prop where
  original_bounds : FixedStateBounds 1 s.g
  center_bound : gCenter ≤ 18
  center_even : gCenter % 2 = 0
  next_low : next.g.low = (x.g + s.g.low) / 10
  next_high : next.g.high = (gCenter + next.g.low) / 10
  entry_high : s.g.high = (x.g + next.g.high) / 10
  next_delay : next.g.delay = Int.ofNat ((x.g + next.g.high) % 10)
  first_output : x.e = (x.g + s.g.low) % 10 + s.g.delay.toNat
  extra_output : lastE =
    (gCenter + next.g.low) % 10 + (x.g + next.g.high) % 10
  nine_alias :
    x.g = 9 →
      s.g.low = 0 ∧ next.g.low = 0 ∧ x.e = 9 + s.g.delay.toNat ∧
      ((next.g.high = 0 ∧ s.g.high = 0 ∧ next.g.delay = 9 ∧
          gCenter ≤ 8 ∧ lastE = gCenter + 9) ∨
       (next.g.high = 1 ∧ s.g.high = 1 ∧ next.g.delay = 0 ∧
          10 ≤ gCenter ∧ lastE + 10 = gCenter))
  small_or_alias :
    x.e ≤ lastE + 10 ∨
      (x.g = 9 ∧ s.g.low = 0 ∧ next.g.low = 0 ∧
        next.g.high = 1 ∧ s.g.high = 1 ∧ next.g.delay = 0 ∧
        lastE + 10 = gCenter ∧ x.e = 9 + s.g.delay.toNat)

theorem odd_high_g_completion
    (s next final : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds s)
    (block : OddCenterBlock s next final x hCenter gCenter last before after)
    (eHigh : 10 ≤ x.e) :
    OddCenterBlock s next final x hCenter gCenter last before after ∧
      OddHighGAt s next x gCenter last.e := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, bg, _be, _ba, _bb⟩
  have gBound := block.pair_g.1.1
  have gLow := bg.2.1
  have nextBit := block.pair_g.1.2.2.1
  have reflected := block.pair_g.1.2.2.2.1
  have step := block.pair_g.1.2.2.2.2
  have nextLow := congrArg State.low step
  change next.g.low = (x.g + s.g.low) / 10 at nextLow
  have nextEnd : next.g.overflow = 1 := by
    simpa [nextState, bg.1] using congrArg State.overflow step
  have nextDelay : next.g.delay = Int.ofNat ((x.g + next.g.high) % 10) := by
    simpa [nextState, bg.1] using congrArg State.delay step
  have centerBound : gCenter ≤ 18 := block.g_end.1.2.1
  have centerEven : gCenter % 2 = 0 := block.g_end.1.2.2.1
  have nextHigh : next.g.high = (gCenter + next.g.low) / 10 :=
    block.g_end.1.2.2.2.symm
  have emitted : (x.g + s.g.low) % 10 + s.g.delay.toNat = x.e := by
    simpa [emit, bg.1] using block.pair_g.2
  have extraEquation :
      (gCenter + next.g.low) % 10 + (x.g + next.g.high) % 10 = last.e := by
    simpa [terminalExtra, nextEnd, nextDelay] using block.g_end.2.1
  have delayUpper : s.g.delay.toNat ≤ 9 := by
    rcases bg.2.2.2.2 with flat | growing <;> omega
  have aliases :
      x.g = 9 →
        s.g.low = 0 ∧ next.g.low = 0 ∧ x.e = 9 + s.g.delay.toNat ∧
        ((next.g.high = 0 ∧ s.g.high = 0 ∧ next.g.delay = 9 ∧
            gCenter ≤ 8 ∧ last.e = gCenter + 9) ∨
         (next.g.high = 1 ∧ s.g.high = 1 ∧ next.g.delay = 0 ∧
            10 ≤ gCenter ∧ last.e + 10 = gCenter)) := by
    intro nine
    have ordinaryZero : s.g.low = 0 := by omega
    have nextZero : next.g.low = 0 := by omega
    refine ⟨ordinaryZero, nextZero, by omega, ?_⟩
    have ports : next.g.high = 0 ∨ next.g.high = 1 := by omega
    rcases ports with zero | one
    · exact Or.inl ⟨zero, by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨one, by omega, by omega, by omega, by omega⟩
  have restriction :
      x.e ≤ last.e + 10 ∨
        (x.g = 9 ∧ s.g.low = 0 ∧ next.g.low = 0 ∧
          next.g.high = 1 ∧ s.g.high = 1 ∧ next.g.delay = 0 ∧
          last.e + 10 = gCenter ∧ x.e = 9 + s.g.delay.toNat) := by
    by_cases small : x.e ≤ last.e + 10
    · exact Or.inl small
    · have nine : x.g = 9 := by omega
      obtain ⟨ordinaryZero, nextZero, pairEquation, ports⟩ := aliases nine
      rcases ports with low | high
      · omega
      · exact Or.inr ⟨nine, ordinaryZero, nextZero, high.1, high.2.1,
          high.2.2.1, high.2.2.2.2, pairEquation⟩
  exact ⟨block, {
    original_bounds := bg
    center_bound := centerBound
    center_even := centerEven
    next_low := nextLow
    next_high := nextHigh
    entry_high := reflected.symm
    next_delay := nextDelay
    first_output := emitted.symm
    extra_output := extraEquation.symm
    nine_alias := aliases
    small_or_alias := restriction
  }⟩

structure OddHighTerminalAt
    (s next final : NineControl) (x : NineLabels)
    (gCenter : Nat) (last : LastFour) : Prop where
  numbers : OddHighNumbers x.e last.e s.b.low
  e_entry : s.e.low = 0 ∧ s.e.high = 1
  a_entry_low : s.a.low = 0
  e_next_low : next.e.low = 1
  e_equations :
    final.e.low = (last.e + next.e.low) / 10 ∧
    final.e.high = final.e.low ∧
    next.e.high = (last.e + final.e.high) / 10 ∧
    x.a = (x.e + s.e.low) % 10 + (x.e + next.e.high) % 10 ∧
    last.a = (last.e + next.e.low) % 10 + (last.e + final.e.high) % 10
  a_equations :
    next.a.low = (x.a + s.a.low) / 10 ∧
    final.a.low = (last.a + next.a.low) / 10 ∧
    final.a.high = final.a.low ∧
    next.a.high = (last.a + final.a.high) / 10 ∧
    s.a.high = (x.a + next.a.high) / 10 ∧
    x.b = (x.a + s.a.low) % 10 + (x.a + next.a.high) % 10 ∧
    last.b = (last.a + next.a.low) % 10 + (last.a + final.a.high) % 10
  b_equations :
    next.b.low = (x.b + s.b.low) / 10 ∧
    final.b.low = (last.b + next.b.low) / 10 ∧
    final.b.high = final.b.low ∧
    next.b.high = (last.b + final.b.high) / 10 ∧
    s.b.high = (x.b + next.b.high) / 10 ∧
    x.d = (x.b + s.b.low) % 10 + (x.b + next.b.high) % 10 ∧
    last.d = (last.b + next.b.low) % 10 + (last.b + final.b.high) % 10
  g_complete : OddHighGAt s next x gCenter last.e

theorem odd_high_terminal_profile
    (s next final : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds s)
    (block : OddCenterBlock s next final x hCenter gCenter last before after)
    (eLow : s.e.low = 0) (aLow : s.a.low = 0)
    (eHigh : 10 ≤ x.e) (aBorn : 10 ≤ x.a ∨ 10 ≤ last.a) :
    OddCenterBlock s next final x hCenter gCenter last before after ∧
      OddHighTerminalAt s next final x gCenter last := by
  have gComplete := (odd_high_g_completion _ _ _ _ _ _ _ _ _ bounded block eHigh).2
  have gRestriction : x.e ≤ last.e + 10 ∨ last.e % 2 = 0 := by
    rcases gComplete.small_or_alias with small | alias
    · exact Or.inl small
    · have even := gComplete.center_even
      exact Or.inr (by omega)
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, be, ba, bb⟩
  obtain ⟨el, efl, efh, eh, er, ea, ec⟩ := flat_pair_extra_equations
    s.e next.e final.e x.e last.e x.a last.a be.1 block.pair_e block.extra_e block.e_end
  obtain ⟨al, afl, afh, ah, ar, ab, ac⟩ := flat_pair_extra_equations
    s.a next.a final.a x.a last.a x.b last.b ba.1 block.pair_a block.extra_a block.a_end
  obtain ⟨bl, bfl, bfh, bh, br, bd, bc⟩ := flat_pair_extra_equations
    s.b next.b final.b x.b last.b x.d last.d bb.1 block.pair_b block.extra_b block.b_end
  have ePairBound := block.pair_e.1.1
  have aPairBound := block.pair_a.1.1
  have bPairBound := block.pair_b.1.1
  have eNextBit := block.pair_e.1.2.2.1
  have aNextBit := block.pair_a.1.2.2.1
  have bNextBit := block.pair_b.1.2.2.1
  have eLastBound := block.extra_e.1.1
  have aLastBound := block.extra_a.1.1
  have bLastBound := block.extra_b.1.1
  have bBit := bb.2.1
  have dPair := block.d_pair_low
  have dExtra := block.d_extra_low
  have eNextOne : next.e.low = 1 := by omega
  have numbers : OddHighNumbers x.e last.e s.b.low := by
    unfold OddHighNumbers
    by_cases aHigh : 10 ≤ x.a
    · have lastChoices :
          last.e = 0 ∨ last.e = 2 ∨ last.e = 4 ∨ last.e = 5 ∨ last.e = 7 ∨
          last.e = 9 ∨ last.e = 11 ∨ last.e = 12 ∨ last.e = 14 ∨
          last.e = 16 ∨ last.e = 17 := by omega
      rcases lastChoices with h0 | h2 | h4 | h5 | h7 | h9 | h11 | h12 | h14 | h16 | h17 <;> omega
    · have lastChoices :
          last.e = 5 ∨ last.e = 7 ∨ last.e = 14 ∨ last.e = 16 ∨ last.e = 17 := by omega
      rcases lastChoices with h5 | h7 | h14 | h16 | h17 <;> omega
  exact ⟨block, {
    numbers := numbers
    e_entry := ⟨eLow, by omega⟩
    a_entry_low := aLow
    e_next_low := eNextOne
    e_equations := ⟨efl, efh, eh, ea, ec⟩
    a_equations := ⟨al, afl, afh, ah, ar, ab, ac⟩
    b_equations := ⟨bl, bfl, bfh, bh, br, bd, bc⟩
    g_complete := gComplete
  }⟩

structure TerminalHighBirthAt
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags) : Prop where
  original : TerminalBirthAt n parity states labels flags
  completion :
    match parity with
    | .even =>
      ∃ center : LastFour,
        EvenCenterBlock (states n) (states (n + 1)) (labels n) center
          (flags n) (flags (n + 2)) ∧
        ((flags n).e = false → (flags n).a = false → 10 ≤ (labels n).e →
          EvenHighTerminalAt (states n) (states (n + 1)) (labels n) center)
    | .odd =>
      ∃ (hCenter gCenter : Nat) (last : LastFour),
        OddCenterBlock (states n) (states (n + 1)) (states (n + 2))
          (labels n) hCenter gCenter last (flags n) (flags (n + 2)) ∧
        ((flags n).e = false → (flags n).a = false → 10 ≤ (labels n).e →
          OddHighTerminalAt (states n) (states (n + 1)) (states (n + 2))
            (labels n) gCenter last)

theorem residual_terminal_high_birth
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags)
    (given : TerminalBirthAt n parity states labels flags) :
    TerminalHighBirthAt n parity states labels flags := by
  have lower : 3 ≤ n := by have := given.original.room; omega
  have bounded := given.original.bounded n lower (by omega)
  have ordinary := given.unset_ordinary n lower (by omega)
  refine ⟨given, ?_⟩
  cases parity with
  | even =>
    obtain ⟨center, block, _eBirth, aBirth, _neutral, _nine⟩ := given.completion
    refine ⟨center, block, ?_⟩
    intro eAbsent aAbsent high
    have born := aBirth aAbsent
    have aBorn : 10 ≤ (labels n).a ∨ 10 ≤ center.a := by
      rcases born.2.2.2 with first | low | nine
      · exact Or.inl first.1
      · exact Or.inr low.2.1
      · exact Or.inr nine.2.1
    exact (even_high_terminal_profile _ _ _ _ _ _ bounded block
      (ordinary.1 eAbsent) (ordinary.2 aAbsent) high aBorn).2
  | odd =>
    obtain ⟨hCenter, gCenter, last, block, _eBirth, aBirth, _neutral, _nine⟩ := given.completion
    refine ⟨hCenter, gCenter, last, block, ?_⟩
    intro eAbsent aAbsent high
    have born := aBirth aAbsent
    have aBorn : 10 ≤ (labels n).a ∨ 10 ≤ last.a := by
      rcases born.2.2.2 with first | low | nine
      · exact Or.inl first.1
      · exact Or.inr low.2.1
      · exact Or.inr nine.2.1
    exact (odd_high_terminal_profile _ _ _ _ _ _ _ _ _ bounded block
      (ordinary.1 eAbsent) (ordinary.2 aAbsent) high aBorn).2

theorem actual_terminal_high_birth_at_witness
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (held : Direct196Nongrowth.KFourIncomingElevenTwelveHistory.IncomingElevenTwelveHistoryAt
      t L W U K d e g h p)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w) :
    Direct196Nongrowth.KFourIncomingElevenTwelveHistory.IncomingElevenTwelveHistoryAt
      t L W U K d e g h p ∧
    NinePrefixToCenterAt L W U K J d e g h p u v w ∧
    ((J = 2 * (J / 2) ∧
      TerminalHighBirthAt (J / 2) .even
        (controlAt J (witnessWords L W U K J d e g h p u v w))
        (labelsAt (witnessWords L W U K J d e g h p u v w))
        (flagsAt (witnessWords L W U K J d e g h p u v w))) ∨
     (J = 2 * (J / 2) + 1 ∧
      TerminalHighBirthAt (J / 2) .odd
        (controlAt J (witnessWords L W U K J d e g h p u v w))
        (labelsAt (witnessWords L W U K J d e g h p u v w))
        (flagsAt (witnessWords L W U K J d e g h p u v w)))) := by
  have supplied := (actual_terminal_birth_at_witness
    t L W U K J d e g h p u v w held path).2.2
  refine ⟨held, path, ?_⟩
  rcases supplied with even | odd
  · exact Or.inl ⟨even.1, residual_terminal_high_birth _ _ _ _ _ even.2⟩
  · exact Or.inr ⟨odd.1, residual_terminal_high_birth _ _ _ _ _ odd.2⟩

end Direct196Nongrowth.KFourNineMapTerminalHighBirth
