import P196.Direct196Nongrowth.KFourNineMapResidualRelation

/-!
Terminal creation of high flags on the same residual trace.
The unset-flag carry supplier is proved from the actual cut3 control and
the retained cell recurrence. No global all-high invariant is assumed.
Both the coefficient9 alias and pair/true-center versus pair/extra
completion remain explicit. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourNineMapTerminalBirth

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation

set_option autoImplicit false
set_option Elab.async false

private theorem unset_flag_carry
    (n : Nat) (states : Nat → State) (flags : Nat → Bool) (labels : Nat → Nat)
    (initialLow : (states 3).low = 0)
    (steps : ∀ i, 3 ≤ i → i < n →
      Transition (states i) (labels i) (states (i + 1)) ∧
      flags (i + 1) = (flags i || decide (10 ≤ labels i))) :
    ∀ i, 3 ≤ i → i ≤ n → flags i = false → (states i).low = 0 := by
  intro i
  induction i with
  | zero => intro lower upper absent; omega
  | succ i ih =>
    intro lower upper absent
    by_cases initial : i + 1 = 3
    · simpa only [initial] using initialLow
    · have lowerOld : 3 ≤ i := by omega
      obtain ⟨cell, flagEquation⟩ := steps i lowerOld (by omega)
      have oldAbsent : flags i = false := by
        cases old : flags i with
        | false => exact old
        | true => simp [old, absent] at flagEquation
      have labelLow : labels i ≤ 9 := by
        by_contra failed
        have high : 10 ≤ labels i := by omega
        simp [oldAbsent, absent, high] at flagEquation
      have oldLow := ih lowerOld (by omega) oldAbsent
      have nextLow := congrArg State.low cell.2.2.2.2
      change (states (i + 1)).low = (labels i + (states i).low) / 10 at nextLow
      rw [oldLow] at nextLow
      omega

theorem residual_unset_ordinary
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags) :
    ResidualTrace n parity states labels flags ∧
      ∀ i, 3 ≤ i → i ≤ n →
        ((flags i).e = false → (states i).e.low = 0) ∧
        ((flags i).a = false → (states i).a.low = 0) := by
  obtain ⟨bits, _compatible, first⟩ := trace.start
  have initialE : (states 3).e.low = 0 := by
    simpa [cutControl] using congrArg (fun s : NineControl => s.e.low) first
  have initialA : (states 3).a.low = 0 := by
    simpa [cutControl] using congrArg (fun s : NineControl => s.a.low) first
  have eSteps : ∀ i, 3 ≤ i → i < n →
      Transition (states i).e (labels i).e (states (i + 1)).e ∧
      (flags (i + 1)).e = ((flags i).e || decide (10 ≤ (labels i).e)) := by
    intro i lower upper
    have cell := trace.steps i lower upper
    exact ⟨cell.1.e.1, congrArg HighFlags.e cell.2⟩
  have aSteps : ∀ i, 3 ≤ i → i < n →
      Transition (states i).a (labels i).a (states (i + 1)).a ∧
      (flags (i + 1)).a = ((flags i).a || decide (10 ≤ (labels i).a)) := by
    intro i lower upper
    have cell := trace.steps i lower upper
    exact ⟨cell.1.a.1, congrArg HighFlags.a cell.2⟩
  have eLow := unset_flag_carry n (fun i => (states i).e)
    (fun i => (flags i).e) (fun i => (labels i).e) initialE eSteps
  have aLow := unset_flag_carry n (fun i => (states i).a)
    (fun i => (flags i).a) (fun i => (labels i).a) initialA aSteps
  exact ⟨trace, fun i lower upper =>
    ⟨eLow i lower upper, aLow i lower upper⟩⟩

/-- Each arm fixes genuine entry/next ports. The coefficient9 arm is not
merged with either a low first pair or an ordinary-carry-one first pair. -/
def BirthCellAt (s next : State) (first last : Nat) : Prop :=
  s.low = 0 ∧ first ≤ 18 ∧ last ≤ 18 ∧
    ((10 ≤ first ∧ s.high = 1 ∧ next.low = 1) ∨
     (first ≤ 8 ∧ 10 ≤ last ∧ s.high = 0 ∧ next.low = 0 ∧ next.high = 1) ∨
     (first = 9 ∧ 10 ≤ last ∧ s.high = 1 ∧ next.low = 0 ∧ next.high = 1))

private theorem born_tail_high
    (old new : Bool) (first last : Nat)
    (absent : old = false) (present : new = true)
    (update : new = ((old || decide (10 ≤ first)) || decide (10 ≤ last))) :
    10 ≤ first ∨ 10 ≤ last := by
  by_cases firstHigh : 10 ≤ first
  · exact Or.inl firstHigh
  · by_cases lastHigh : 10 ≤ last
    · exact Or.inr lastHigh
    · simp [absent, present, firstHigh, lastHigh] at update

private theorem birth_from_ports
    (s next : State) (first last : Nat)
    (low : s.low = 0) (cell : Transition s first next)
    (lastBound : last ≤ 18) (born : 10 ≤ first ∨ 10 ≤ last)
    (future : next.low = 0 → 10 ≤ last → next.high = 1) :
    BirthCellAt s next first last := by
  rcases cell with ⟨firstBound, _started, bit, reflected, step⟩
  have nextLow := congrArg State.low step
  change next.low = (first + s.low) / 10 at nextLow
  rw [low] at nextLow
  refine ⟨low, firstBound, lastBound, ?_⟩
  by_cases firstHigh : 10 ≤ first
  · exact Or.inl ⟨firstHigh, by omega, by omega⟩
  · have lastHigh : 10 ≤ last := by omega
    have nextZero : next.low = 0 := by omega
    have nextOne := future nextZero lastHigh
    by_cases nine : first = 9
    · exact Or.inr (Or.inr ⟨nine, lastHigh, by omega, nextZero, nextOne⟩)
    · exact Or.inr (Or.inl ⟨by omega, lastHigh, by omega, nextZero, nextOne⟩)

private theorem true_center_birth
    (s next : State) (first last output centerOutput : Nat)
    (low : s.low = 0) (pair : OriginalCell s first next output)
    (center : TerminalLink next (some last) none (some centerOutput))
    (born : 10 ≤ first ∨ 10 ≤ last) :
    BirthCellAt s next first last := by
  have lastBound : last ≤ 18 := center.1.2.1
  apply birth_from_ports s next first last low pair.1 lastBound born
  intro nextZero lastHigh
  have reflected := center.1.2.2.2
  rw [nextZero] at reflected
  omega

private theorem extra_pair_birth
    (s next final : State) (first last output lastOutput : Nat)
    (low : s.low = 0) (pair : OriginalCell s first next output)
    (extra : OriginalCell next last final lastOutput)
    (center : TerminalLink final none none none)
    (born : 10 ≤ first ∨ 10 ≤ last) :
    BirthCellAt s next first last := by
  have lastBound : last ≤ 18 := extra.1.1
  apply birth_from_ports s next first last low pair.1 lastBound born
  intro nextZero lastHigh
  have finalLow := congrArg State.low extra.1.2.2.2.2
  change final.low = (last + next.low) / 10 at finalLow
  rw [nextZero] at finalLow
  have finalOne : final.low = 1 := by omega
  have centerPorts : final.low = final.high := center.1.2
  have reflected := extra.1.2.2.2.1
  omega

theorem even_terminal_birth_fields
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock s next x center before after)
    (allHigh : after = ⟨true, true, true⟩)
    (eOrdinary : before.e = false → s.e.low = 0)
    (aOrdinary : before.a = false → s.a.low = 0) :
    EvenCenterBlock s next x center before after ∧
      (before.e = false → BirthCellAt s.e next.e x.e center.e) ∧
      (before.a = false → BirthCellAt s.a next.a x.a center.a) := by
  refine ⟨block, ?_, ?_⟩
  · intro absent
    have born := born_tail_high before.e after.e x.e center.e absent
      (by simpa using congrArg HighFlags.e allHigh) (congrArg HighFlags.e block.flags)
    exact true_center_birth _ _ _ _ _ _ (eOrdinary absent) block.pair_e block.e_end born
  · intro absent
    have born := born_tail_high before.a after.a x.a center.a absent
      (by simpa using congrArg HighFlags.a allHigh) (congrArg HighFlags.a block.flags)
    exact true_center_birth _ _ _ _ _ _ (aOrdinary absent) block.pair_a block.a_end born

theorem odd_terminal_birth_fields
    (s next final : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock s next final x hCenter gCenter last before after)
    (allHigh : after = ⟨true, true, true⟩)
    (eOrdinary : before.e = false → s.e.low = 0)
    (aOrdinary : before.a = false → s.a.low = 0) :
    OddCenterBlock s next final x hCenter gCenter last before after ∧
      (before.e = false → BirthCellAt s.e next.e x.e last.e) ∧
      (before.a = false → BirthCellAt s.a next.a x.a last.a) := by
  refine ⟨block, ?_, ?_⟩
  · intro absent
    have born := born_tail_high before.e after.e x.e last.e absent
      (by simpa using congrArg HighFlags.e allHigh) (congrArg HighFlags.e block.flags)
    exact extra_pair_birth _ _ _ _ _ _ _ (eOrdinary absent)
      block.pair_e block.extra_e block.e_end born
  · intro absent
    have born := born_tail_high before.a after.a x.a last.a absent
      (by simpa using congrArg HighFlags.a allHigh) (congrArg HighFlags.a block.flags)
    exact extra_pair_birth _ _ _ _ _ _ _ (aOrdinary absent)
      block.pair_a block.extra_a block.a_end born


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

structure EvenNineBirthProfileAt
    (s next : NineControl) (x : NineLabels) (center : LastFour) : Prop where
  e_pair : x.e = 9
  e_center : center.e = 18
  a_pair : x.a = 9
  a_center : center.a = 16
  b_pair : x.b = 9
  b_center : center.b = 12
  e_entry : s.e.low = 0 ∧ s.e.high = 1
  a_entry : s.a.low = 0 ∧ s.a.high = 1
  b_reflected : s.b.high = 1
  e_next : next.e.low = 0 ∧ next.e.high = 1
  a_next : next.a.low = 0 ∧ next.a.high = 1
  b_modes :
    (s.b.low = 0 ∧ next.b.low = 0 ∧ next.b.high = 1 ∧ x.d = 9 ∧ center.d = 4) ∨
    (s.b.low = 1 ∧ next.b.low = 1 ∧ next.b.high = 1 ∧ x.d = 0 ∧ center.d = 6)

theorem even_nine_birth_profile
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (bounded : NineBounds s)
    (block : EvenCenterBlock s next x center before after)
    (allHigh : after = ⟨true, true, true⟩)
    (eAbsent : before.e = false) (aAbsent : before.a = false)
    (eLow : s.e.low = 0) (aLow : s.a.low = 0) (nine : x.e = 9) :
    EvenCenterBlock s next x center before after ∧
      EvenNineBirthProfileAt s next x center := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, be, ba, bb⟩
  have eBorn := born_tail_high before.e after.e x.e center.e eAbsent
    (by simpa using congrArg HighFlags.e allHigh) (congrArg HighFlags.e block.flags)
  have aBorn := born_tail_high before.a after.a x.a center.a aAbsent
    (by simpa using congrArg HighFlags.a allHigh) (congrArg HighFlags.a block.flags)
  obtain ⟨el, eh, er, ea, ec⟩ := flat_pair_center_equations
    s.e next.e x.e center.e x.a center.a be.1 block.pair_e block.e_end
  obtain ⟨al, ah, ar, ab, ac⟩ := flat_pair_center_equations
    s.a next.a x.a center.a x.b center.b ba.1 block.pair_a block.a_end
  obtain ⟨bl, bh, br, bd, bc⟩ := flat_pair_center_equations
    s.b next.b x.b center.b x.d center.d bb.1 block.pair_b block.b_end
  have ceBound : center.e ≤ 18 := block.e_end.1.2.1
  have ceEven : center.e % 2 = 0 := block.e_end.1.2.2.1
  have caBound : center.a ≤ 18 := block.a_end.1.2.1
  have bBit := bb.2.1
  have dPair := block.d_pair_low
  have dCenter := block.d_center_low
  have eNextZero : next.e.low = 0 := by omega
  have eCenterHigh : 10 ≤ center.e := by omega
  have eNextOne : next.e.high = 1 := by omega
  have aNine : x.a = 9 := by omega
  have aNextZero : next.a.low = 0 := by omega
  have aCenterHigh : 10 ≤ center.a := by omega
  have aNextOne : next.a.high = 1 := by omega
  have bNine : x.b = 9 := by omega
  have eChoices : center.e = 16 ∨ center.e = 18 := by omega
  have eEighteen : center.e = 18 := by
    rcases eChoices with sixteen | eighteen
    · have aTwelve : center.a = 12 := by omega
      have bFour : center.b = 4 := by omega
      have lowChoices : s.b.low = 0 ∨ s.b.low = 1 := by omega
      rcases lowChoices with zero | one <;> omega
    · exact eighteen
  have aSixteen : center.a = 16 := by omega
  have bTwelve : center.b = 12 := by omega
  refine ⟨block, {
    e_pair := nine
    e_center := eEighteen
    a_pair := aNine
    a_center := aSixteen
    b_pair := bNine
    b_center := bTwelve
    e_entry := ⟨eLow, by omega⟩
    a_entry := ⟨aLow, by omega⟩
    b_reflected := by omega
    e_next := ⟨eNextZero, eNextOne⟩
    a_next := ⟨aNextZero, aNextOne⟩
    b_modes := ?_
  }⟩
  have lowChoices : s.b.low = 0 ∨ s.b.low = 1 := by omega
  rcases lowChoices with zero | one
  · exact Or.inl ⟨zero, by omega, by omega, by omega, by omega⟩
  · exact Or.inr ⟨one, by omega, by omega, by omega, by omega⟩

structure OddNineBirthProfileAt
    (s next final : NineControl) (x : NineLabels) (last : LastFour) : Prop where
  e_pair : x.e = 9
  a_pair : x.a = 9
  b_pair : x.b = 9
  e_entry : s.e.low = 0 ∧ s.e.high = 1
  a_entry : s.a.low = 0 ∧ s.a.high = 1
  e_next : next.e.low = 0 ∧ next.e.high = 1
  a_next : next.a.low = 0 ∧ next.a.high = 1
  e_final : final.e.low = 1 ∧ final.e.high = 1
  a_final : final.a.low = 1 ∧ final.a.high = 1
  modes :
    (last.e = 15 ∧ last.a = 11 ∧ last.b = 3 ∧
      s.b.low = 1 ∧ s.b.high = 0 ∧ next.b.low = 1 ∧ next.b.high = 0 ∧
      final.b.low = 0 ∧ final.b.high = 0 ∧ x.d = 9 ∧ last.d = 7) ∨
    (last.e = 17 ∧ last.a = 15 ∧ last.b = 11 ∧
      s.b.high = 1 ∧ next.b.high = 1 ∧ final.b.low = 1 ∧ final.b.high = 1 ∧
      ((s.b.low = 0 ∧ next.b.low = 0 ∧ x.d = 9 ∧ last.d = 3) ∨
       (s.b.low = 1 ∧ next.b.low = 1 ∧ x.d = 0 ∧ last.d = 4)))

theorem odd_nine_birth_profile
    (s next final : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds s)
    (block : OddCenterBlock s next final x hCenter gCenter last before after)
    (allHigh : after = ⟨true, true, true⟩)
    (eAbsent : before.e = false) (aAbsent : before.a = false)
    (eLow : s.e.low = 0) (aLow : s.a.low = 0) (nine : x.e = 9) :
    OddCenterBlock s next final x hCenter gCenter last before after ∧
      OddNineBirthProfileAt s next final x last := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, be, ba, bb⟩
  have eBorn := born_tail_high before.e after.e x.e last.e eAbsent
    (by simpa using congrArg HighFlags.e allHigh) (congrArg HighFlags.e block.flags)
  have aBorn := born_tail_high before.a after.a x.a last.a aAbsent
    (by simpa using congrArg HighFlags.a allHigh) (congrArg HighFlags.a block.flags)
  obtain ⟨el, efl, efh, eh, er, ea, ec⟩ := flat_pair_extra_equations
    s.e next.e final.e x.e last.e x.a last.a be.1 block.pair_e block.extra_e block.e_end
  obtain ⟨al, afl, afh, ah, ar, ab, ac⟩ := flat_pair_extra_equations
    s.a next.a final.a x.a last.a x.b last.b ba.1 block.pair_a block.extra_a block.a_end
  obtain ⟨bl, bfl, bfh, bh, br, bd, bc⟩ := flat_pair_extra_equations
    s.b next.b final.b x.b last.b x.d last.d bb.1 block.pair_b block.extra_b block.b_end
  have eBound : last.e ≤ 18 := block.extra_e.1.1
  have aBound : last.a ≤ 18 := block.extra_a.1.1
  have bBit := bb.2.1
  have dPair := block.d_pair_low
  have dExtra := block.d_extra_low
  have eNextZero : next.e.low = 0 := by omega
  have eLastHigh : 10 ≤ last.e := by omega
  have eFinalOne : final.e.low = 1 := by omega
  have eNextOne : next.e.high = 1 := by omega
  have aNine : x.a = 9 := by omega
  have aNextZero : next.a.low = 0 := by omega
  have aLastHigh : 10 ≤ last.a := by omega
  have aFinalOne : final.a.low = 1 := by omega
  have aNextOne : next.a.high = 1 := by omega
  have bNine : x.b = 9 := by omega
  have eChoices : last.e = 15 ∨ last.e = 16 ∨ last.e = 17 ∨ last.e = 18 := by omega
  have surviving : last.e = 15 ∨ last.e = 17 := by
    rcases eChoices with fifteen | sixteen | seventeen | eighteen
    · exact Or.inl fifteen
    · have aThirteen : last.a = 13 := by omega
      have bSeven : last.b = 7 := by omega
      omega
    · exact Or.inr seventeen
    · have aSeventeen : last.a = 17 := by omega
      have bFifteen : last.b = 15 := by omega
      omega
  refine ⟨block, {
    e_pair := nine
    a_pair := aNine
    b_pair := bNine
    e_entry := ⟨eLow, by omega⟩
    a_entry := ⟨aLow, by omega⟩
    e_next := ⟨eNextZero, eNextOne⟩
    a_next := ⟨aNextZero, aNextOne⟩
    e_final := ⟨eFinalOne, by omega⟩
    a_final := ⟨aFinalOne, by omega⟩
    modes := ?_
  }⟩
  rcases surviving with fifteen | seventeen
  · have aEleven : last.a = 11 := by omega
    have bThree : last.b = 3 := by omega
    exact Or.inl ⟨fifteen, aEleven, bThree, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  · have aFifteen : last.a = 15 := by omega
    have bEleven : last.b = 11 := by omega
    refine Or.inr ⟨seventeen, aFifteen, bEleven, by omega, by omega,
      by omega, by omega, ?_⟩
    have lowChoices : s.b.low = 0 ∨ s.b.low = 1 := by omega
    rcases lowChoices with zero | one
    · exact Or.inl ⟨zero, by omega, by omega, by omega⟩
    · exact Or.inr ⟨one, by omega, by omega, by omega⟩


def EvenNineGrowingEntry (s : NineControl) (x : NineLabels) : Prop :=
  (x.g = 9 ∧ s.g.low = 0 ∧ s.g.high = 0 ∧ s.g.delay = 0) ∨
  (x.g = 18 ∧ s.g.high = 1 ∧ s.g.low + s.g.delay.toNat = 1)

theorem even_nine_g_entry
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (bounded : NineBounds s)
    (block : EvenCenterBlock s next x center before after)
    (pairNine : x.e = 9) (centerEighteen : center.e = 18) :
    EvenCenterBlock s next x center before after ∧ EvenNineGrowingEntry s x := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, bg, _be, _ba, _bb⟩
  have gBit := bg.2.1
  have labelBound := block.pair_g.1.1
  have nextBit := block.pair_g.1.2.2.1
  have reflected := block.pair_g.1.2.2.2.1
  have step := block.pair_g.1.2.2.2.2
  have lowEquation := congrArg State.low step
  change next.g.low = (x.g + s.g.low) / 10 at lowEquation
  have nextEnd : next.g.overflow = 1 := by
    simpa [nextState, bg.1] using congrArg State.overflow step
  have nextDelay : next.g.delay = Int.ofNat ((x.g + next.g.high) % 10) := by
    simpa [nextState, bg.1] using congrArg State.delay step
  have centerEquation := block.g_end.2.2
  simp [terminalCenter, nextEnd, nextDelay, centerEighteen] at centerEquation
  have endPorts : next.g.low = next.g.high := block.g_end.1.2
  have emitted : (x.g + s.g.low) % 10 + s.g.delay.toNat = 9 := by
    simpa [emit, bg.1, pairNine] using block.pair_g.2
  have delayNonnegative : 0 ≤ s.g.delay := by
    rcases bg.2.2.2.2 with flat | growing
    · omega
    · exact growing.2.1
  have alternatives :
      (x.g = 9 ∧ next.g.high = 0) ∨
      (x.g = 18 ∧ next.g.high = 1) := by omega
  refine ⟨block, ?_⟩
  rcases alternatives with nine | eighteen
  · exact Or.inl ⟨nine.1, by omega, by omega, by omega⟩
  · refine Or.inr ⟨eighteen.1, by omega, ?_⟩
    have residue : (x.g + s.g.low) % 10 = 8 + s.g.low := by omega
    omega


private theorem flat_nine_equations
    (s next : State) (output : Nat)
    (flat : s.overflow = 0) (ordinary : s.low ≤ 1)
    (cell : OriginalCell s 9 next output) :
    next.low = s.low ∧ next.high = s.high ∧
      s.high ≤ 1 ∧ output + 9 * (s.low + s.high) = 18 := by
  have bit := cell.1.2.2.1
  have reflected := cell.1.2.2.2.1
  have lowEquation := congrArg State.low cell.1.2.2.2.2
  change next.low = (9 + s.low) / 10 at lowEquation
  have emitted : output = (9 + s.low) % 10 + (9 + next.high) % 10 := by
    simpa [emit, flat] using cell.2.symm
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem flat_eighteen_lower
    (s next : State) (output : Nat)
    (flat : s.overflow = 0) (ordinary : s.low ≤ 1)
    (cell : OriginalCell s 18 next output) : 16 ≤ output := by
  have bit := cell.1.2.2.1
  have emitted : output = (18 + s.low) % 10 + (18 + next.high) % 10 := by
    simpa [emit, flat] using cell.2.symm
  omega

structure NeutralTailEntryAt (s next : NineControl) (x : NineLabels) : Prop where
  a_pair : x.a = 9
  a_ports : next.a.low = s.a.low ∧ next.a.high = s.a.high
  a_balance : x.b + 9 * (s.a.low + s.a.high) = 18
  a_modes :
    (s.a.low + s.a.high = 1 ∧ x.b = 9) ∨
    (s.a.low = 1 ∧ s.a.high = 1 ∧ x.b = 0)
  b_nine : x.b = 9 →
    next.b.low = s.b.low ∧ next.b.high = s.b.high ∧
    1 ≤ s.b.low + s.b.high ∧ x.d + 9 * (s.b.low + s.b.high) = 18
  b_zero : x.b = 0 →
    s.b.high = 0 ∧ next.b.low = 0 ∧ x.d = s.b.low + next.b.high

private theorem nine_chain_low_target
    (s next : NineControl) (x : NineLabels)
    (aFlat : s.a.overflow = 0) (bFlat : s.b.overflow = 0)
    (aBit : s.a.low ≤ 1) (bBit : s.b.low ≤ 1)
    (aNine : x.a = 9)
    (aCell : OriginalCell s.a x.a next.a x.b)
    (bCell : OriginalCell s.b x.b next.b x.d) (dLow : x.d ≤ 9) :
    NeutralTailEntryAt s next x := by
  have aAtNine : OriginalCell s.a 9 next.a x.b := by simpa only [aNine] using aCell
  obtain ⟨aLow, aHigh, aHighBit, balance⟩ :=
    flat_nine_equations s.a next.a x.b aFlat aBit aAtNine
  have noEighteen : x.b ≠ 18 := by
    intro eighteen
    have atEighteen : OriginalCell s.b 18 next.b x.d := by
      simpa only [eighteen] using bCell
    have impossible := flat_eighteen_lower s.b next.b x.d bFlat bBit atEighteen
    omega
  refine {
    a_pair := aNine
    a_ports := ⟨aLow, aHigh⟩
    a_balance := balance
    a_modes := ?_
    b_nine := ?_
    b_zero := ?_
  }
  · by_cases one : s.a.low + s.a.high = 1
    · exact Or.inl ⟨one, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro bNine
    have atNine : OriginalCell s.b 9 next.b x.d := by simpa only [bNine] using bCell
    obtain ⟨bLow, bHigh, _bHighBit, bBalance⟩ :=
      flat_nine_equations s.b next.b x.d bFlat bBit atNine
    exact ⟨bLow, bHigh, by omega, bBalance⟩
  · intro bZero
    have bit := bCell.1.2.2.1
    have reflected := bCell.1.2.2.2.1
    have lowEquation := congrArg State.low bCell.1.2.2.2.2
    change next.b.low = (x.b + s.b.low) / 10 at lowEquation
    have emitted : x.d = (x.b + s.b.low) % 10 + (x.b + next.b.high) % 10 := by
      simpa [emit, bFlat] using bCell.2.symm
    exact ⟨by omega, by omega, by omega⟩

private theorem born_nine_output
    (s next : State) (first last output : Nat)
    (flat : s.overflow = 0) (profile : BirthCellAt s next first last)
    (nine : first = 9) (cell : OriginalCell s first next output) : output = 9 := by
  rcases profile with ⟨low, _firstBound, _lastBound, alternatives⟩
  have nextOne : next.high = 1 := by
    rcases alternatives with high | small | neutral
    · omega
    · omega
    · exact neutral.2.2.2.2
  simpa [emit, flat, low, nine, nextOne] using cell.2.symm

theorem even_terminal_neutral_entry
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (bounded : NineBounds s)
    (block : EvenCenterBlock s next x center before after)
    (aNine : x.a = 9) : NeutralTailEntryAt s next x := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, _be, ba, bb⟩
  exact nine_chain_low_target s next x ba.1 bb.1 ba.2.1 bb.2.1 aNine
    block.pair_a block.pair_b block.d_pair_low

theorem odd_terminal_neutral_entry
    (s next final : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (bounded : NineBounds s)
    (block : OddCenterBlock s next final x hCenter gCenter last before after)
    (aNine : x.a = 9) : NeutralTailEntryAt s next x := by
  rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, _be, ba, bb⟩
  exact nine_chain_low_target s next x ba.1 bb.1 ba.2.1 bb.2.1 aNine
    block.pair_a block.pair_b block.d_pair_low

/-- Complete local terminal information. The trace is kept first; no
finite-to-actual converse or universal high-flag invariant is supplied. -/
structure TerminalBirthAt
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags) : Prop where
  original : ResidualTrace n parity states labels flags
  all_high : flags (n + 2) = ⟨true, true, true⟩
  unset_ordinary : ∀ i, 3 ≤ i → i ≤ n →
    ((flags i).e = false → (states i).e.low = 0) ∧
    ((flags i).a = false → (states i).a.low = 0)
  completion :
    match parity with
    | .even =>
      ∃ center : LastFour,
        EvenCenterBlock (states n) (states (n + 1)) (labels n) center
          (flags n) (flags (n + 2)) ∧
        ((flags n).e = false →
          BirthCellAt (states n).e (states (n + 1)).e (labels n).e center.e) ∧
        ((flags n).a = false →
          BirthCellAt (states n).a (states (n + 1)).a (labels n).a center.a) ∧
        (((labels n).a = 9 → NeutralTailEntryAt (states n) (states (n + 1)) (labels n)) ∧
         ((flags n).e = false → (labels n).e = 9 → (labels n).a = 9)) ∧
        ((flags n).e = false → (flags n).a = false → (labels n).e = 9 →
          EvenNineBirthProfileAt (states n) (states (n + 1)) (labels n) center ∧
          EvenNineGrowingEntry (states n) (labels n))
    | .odd =>
      ∃ (hCenter gCenter : Nat) (last : LastFour),
        OddCenterBlock (states n) (states (n + 1)) (states (n + 2))
          (labels n) hCenter gCenter last (flags n) (flags (n + 2)) ∧
        ((flags n).e = false →
          BirthCellAt (states n).e (states (n + 1)).e (labels n).e last.e) ∧
        ((flags n).a = false →
          BirthCellAt (states n).a (states (n + 1)).a (labels n).a last.a) ∧
        (((labels n).a = 9 → NeutralTailEntryAt (states n) (states (n + 1)) (labels n)) ∧
         ((flags n).e = false → (labels n).e = 9 → (labels n).a = 9)) ∧
        ((flags n).e = false → (flags n).a = false → (labels n).e = 9 →
          OddNineBirthProfileAt (states n) (states (n + 1)) (states (n + 2))
            (labels n) last)

theorem residual_terminal_birth_complete
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (allHigh : flags (n + 2) = ⟨true, true, true⟩) :
    TerminalBirthAt n parity states labels flags := by
  have ordinary := (residual_unset_ordinary n parity states labels flags trace).2
  have lower : 3 ≤ n := by have := trace.room; omega
  have current := ordinary n lower (by omega)
  have bounded := trace.bounded n lower (by omega)
  refine ⟨trace, allHigh, ordinary, ?_⟩
  cases parity with
  | even =>
    obtain ⟨center, block⟩ := trace.terminal
    have fields := (even_terminal_birth_fields _ _ _ _ _ _
      block allHigh current.1 current.2).2
    have eFlat : (states n).e.overflow = 0 := by
      rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, be, _ba, _bb⟩
      exact be.1
    refine ⟨center, block, fields.1, fields.2, ⟨?_, ?_⟩, ?_⟩
    · intro aNine
      exact even_terminal_neutral_entry _ _ _ _ _ _ bounded block aNine
    · intro eAbsent eNine
      exact born_nine_output _ _ _ _ _ eFlat (fields.1 eAbsent) eNine block.pair_e
    intro eAbsent aAbsent nine
    have profile := (even_nine_birth_profile _ _ _ _ _ _ bounded block allHigh
      eAbsent aAbsent (current.1 eAbsent) (current.2 aAbsent) nine).2
    exact ⟨profile, (even_nine_g_entry _ _ _ _ _ _ bounded block
      profile.e_pair profile.e_center).2⟩
  | odd =>
    obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
    have fields := (odd_terminal_birth_fields _ _ _ _ _ _ _ _ _
      block allHigh current.1 current.2).2
    have eFlat : (states n).e.overflow = 0 := by
      rcases bounded with ⟨_bw, _bv, _bu, _bp, _bh, _bg, be, _ba, _bb⟩
      exact be.1
    refine ⟨hCenter, gCenter, last, block, fields.1, fields.2, ⟨?_, ?_⟩, ?_⟩
    · intro aNine
      exact odd_terminal_neutral_entry _ _ _ _ _ _ _ _ _ bounded block aNine
    · intro eAbsent eNine
      exact born_nine_output _ _ _ _ _ eFlat (fields.1 eAbsent) eNine block.pair_e
    intro eAbsent aAbsent nine
    exact (odd_nine_birth_profile _ _ _ _ _ _ _ _ _ bounded block allHigh
      eAbsent aAbsent (current.1 eAbsent) (current.2 aAbsent) nine).2

/-- The same original supplied record provides every extra premise above,
including the final all-three-high fact from original first-hit history. -/
theorem actual_terminal_birth_at_witness
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (held : Direct196Nongrowth.KFourIncomingElevenTwelveHistory.IncomingElevenTwelveHistoryAt
      t L W U K d e g h p)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w) :
    Direct196Nongrowth.KFourIncomingElevenTwelveHistory.IncomingElevenTwelveHistoryAt
      t L W U K d e g h p ∧
    NinePrefixToCenterAt L W U K J d e g h p u v w ∧
    ((J = 2 * (J / 2) ∧
      TerminalBirthAt (J / 2) .even
        (controlAt J (witnessWords L W U K J d e g h p u v w))
        (labelsAt (witnessWords L W U K J d e g h p u v w))
        (flagsAt (witnessWords L W U K J d e g h p u v w))) ∨
     (J = 2 * (J / 2) + 1 ∧
      TerminalBirthAt (J / 2) .odd
        (controlAt J (witnessWords L W U K J d e g h p u v w))
        (labelsAt (witnessWords L W U K J d e g h p u v w))
        (flagsAt (witnessWords L W U K J d e g h p u v w)))) := by
  have supplied := (actual_residual_trace t L W U K J d e g h p u v w held path).2.2
  refine ⟨held, path, ?_⟩
  rcases supplied with even | odd
  · exact Or.inl ⟨even.1, residual_terminal_birth_complete _ _ _ _ _ even.2 path.final_flags⟩
  · exact Or.inr ⟨odd.1, residual_terminal_birth_complete _ _ _ _ _ odd.2 path.final_flags⟩

#print axioms residual_unset_ordinary
#print axioms BirthCellAt
#print axioms even_terminal_birth_fields
#print axioms odd_terminal_birth_fields

#print axioms EvenNineBirthProfileAt
#print axioms even_nine_birth_profile
#print axioms OddNineBirthProfileAt
#print axioms odd_nine_birth_profile

#print axioms EvenNineGrowingEntry
#print axioms even_nine_g_entry
#print axioms TerminalBirthAt
#print axioms residual_terminal_birth_complete
#print axioms actual_terminal_birth_at_witness

#print axioms NeutralTailEntryAt
#print axioms even_terminal_neutral_entry
#print axioms odd_terminal_neutral_entry

end Direct196Nongrowth.KFourNineMapTerminalBirth
