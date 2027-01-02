import P196.Direct196Nongrowth.KFourNineMapActualPrefix

/-!
Exact finite residual relation for the selected nine-map original16 chain.
This source factors each simultaneous step through one Fin19 coefficient
and nine actual reflected bits. It does not enumerate states or assert
an invariant excluding either terminal block.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourNineMapResidualRelation

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory

set_option autoImplicit false
set_option Elab.async false

structure ReflectedBits where
  w : Fin 2
  v : Fin 2
  u : Fin 2
  p : Fin 2
  h : Fin 2
  g : Fin 2
  e : Fin 2
  a : Fin 2
  b : Fin 2

structure DrivenCell where
  labels : NineLabels
  next : NineControl

/-- The nine output labels are emitted in order from one shared input.
No ordinary bit, delay, or later-row coefficient is chosen independently. -/
def driveNine (s : NineControl) (input : Fin 19) (bits : ReflectedBits) : DrivenCell :=
  let w := input.val
  let v := emit s.w w bits.w.val
  let u := emit s.v v bits.v.val
  let p := emit s.u u bits.u.val
  let h := emit s.p p bits.p.val
  let g := emit s.h h bits.h.val
  let e := emit s.g g bits.g.val
  let a := emit s.e e bits.e.val
  let b := emit s.a a bits.a.val
  let d := emit s.b b bits.b.val
  ⟨⟨w, v, u, p, h, g, e, a, b, d⟩,
    ⟨nextState s.w w bits.w.val,
      nextState s.v v bits.v.val,
      nextState s.u u bits.u.val,
      nextState s.p p bits.p.val,
      nextState s.h h bits.h.val,
      nextState s.g g bits.g.val,
      nextState s.e e bits.e.val,
      nextState s.a a bits.a.val,
      nextState s.b b bits.b.val⟩⟩

structure DriveGuards (s : NineControl) (input : Fin 19) (bits : ReflectedBits) : Prop where
  w : ((driveNine s input bits).labels.w + bits.w.val) / 10 = s.w.high
  v : ((driveNine s input bits).labels.v + bits.v.val) / 10 = s.v.high
  u : ((driveNine s input bits).labels.u + bits.u.val) / 10 = s.u.high
  p : ((driveNine s input bits).labels.p + bits.p.val) / 10 = s.p.high
  h : ((driveNine s input bits).labels.h + bits.h.val) / 10 = s.h.high
  g : ((driveNine s input bits).labels.g + bits.g.val) / 10 = s.g.high
  e : ((driveNine s input bits).labels.e + bits.e.val) / 10 = s.e.high
  a : ((driveNine s input bits).labels.a + bits.a.val) / 10 = s.a.high
  b : ((driveNine s input bits).labels.b + bits.b.val) / 10 = s.b.high
  low : (driveNine s input bits).labels.d ≤ 9

/-- A bounded original state emits at most18; this uses no row selection. -/
theorem bounded_emit (ending : Nat) (s : State) (bounded : FixedStateBounds ending s)
    (q beta : Nat) : emit s q beta ≤ 18 := by
  have ordinary := Nat.mod_lt (q + s.low) (by decide : 0 < 10)
  rcases bounded.2.2.2.2 with flat | growing
  · have endZero : s.overflow = 0 := bounded.1.trans flat.1
    have reflected := Nat.mod_lt (q + beta) (by decide : 0 < 10)
    simp only [emit, endZero, if_pos rfl]
    omega
  · have endOne : s.overflow = 1 := bounded.1.trans growing.1
    have delay : s.delay.toNat ≤ 9 := by omega
    simp only [emit, endOne, Nat.one_ne_zero, if_false]
    omega

theorem bounded_next_state (ending : Nat) (s : State)
    (bounded : FixedStateBounds ending s) (q beta : Nat)
    (label : q ≤ 18) (bit : beta ≤ 1) :
    FixedStateBounds ending (nextState s q beta) := by
  have low := bounded.2.1
  have digit := Nat.mod_lt (q + beta) (by decide : 0 < 10)
  refine ⟨bounded.1, ?_, bit, rfl, ?_⟩
  · change (q + s.low) / 10 ≤ 1
    omega
  · rcases bounded.2.2.2.2 with flat | growing
    · exact Or.inl ⟨flat.1, by simp [nextState, bounded.1, flat.1]⟩
    · refine Or.inr ⟨growing.1, ?_, ?_⟩ <;>
        simp only [nextState, bounded.1, growing.1, Nat.one_ne_zero, if_false] <;> omega

theorem generated_original_cell (s : State) (q beta : Nat)
    (started : s.started = true) (label : q ≤ 18) (bit : beta ≤ 1)
    (reflected : (q + beta) / 10 = s.high) :
    OriginalCell s q (nextState s q beta) (emit s q beta) := by
  refine ⟨⟨label, ?_, bit, reflected, rfl⟩, rfl⟩
  intro impossible
  simp [started] at impossible

theorem driven_labels_bounded (s : NineControl) (input : Fin 19)
    (bits : ReflectedBits) (bounded : NineBounds s) :
    (driveNine s input bits).labels.w ≤ 18 ∧
    (driveNine s input bits).labels.v ≤ 18 ∧
    (driveNine s input bits).labels.u ≤ 18 ∧
    (driveNine s input bits).labels.p ≤ 18 ∧
    (driveNine s input bits).labels.h ≤ 18 ∧
    (driveNine s input bits).labels.g ≤ 18 ∧
    (driveNine s input bits).labels.e ≤ 18 ∧
    (driveNine s input bits).labels.a ≤ 18 ∧
    (driveNine s input bits).labels.b ≤ 18 := by
  rcases bounded with ⟨bw, bv, bu, bp, bh, bg, be, ba, bb⟩
  refine ⟨?_, bounded_emit 1 s.w bw _ bits.w.val,
    bounded_emit 0 s.v bv _ bits.v.val,
    bounded_emit 0 s.u bu _ bits.u.val,
    bounded_emit 1 s.p bp _ bits.p.val,
    bounded_emit 0 s.h bh _ bits.h.val,
    bounded_emit 1 s.g bg _ bits.g.val,
    bounded_emit 0 s.e be _ bits.e.val,
    bounded_emit 0 s.a ba _ bits.a.val⟩
  change input.val ≤ 18
  have range := input.isLt
  omega

/-- The guards are exactly the remaining reflected quotient equations
and low D condition; all other transition fields are generated. -/
theorem generated_nine_cell (s : NineControl) (input : Fin 19)
    (bits : ReflectedBits) (bounded : NineBounds s)
    (guards : DriveGuards s input bits) :
    NineCell s (driveNine s input bits).labels (driveNine s input bits).next := by
  obtain ⟨qw, qv, qu, qp, qh, qg, qe, qa, qb⟩ :=
    driven_labels_bounded s input bits bounded
  rcases bounded with ⟨bw, bv, bu, bp, bh, bg, be, ba, bb⟩
  refine {
    w := generated_original_cell s.w _ bits.w.val
      bw.2.2.2.1 qw (by have bound := bits.w.isLt; omega) guards.w
    v := generated_original_cell s.v _ bits.v.val
      bv.2.2.2.1 qv (by have bound := bits.v.isLt; omega) guards.v
    u := generated_original_cell s.u _ bits.u.val
      bu.2.2.2.1 qu (by have bound := bits.u.isLt; omega) guards.u
    p := generated_original_cell s.p _ bits.p.val
      bp.2.2.2.1 qp (by have bound := bits.p.isLt; omega) guards.p
    h := generated_original_cell s.h _ bits.h.val
      bh.2.2.2.1 qh (by have bound := bits.h.isLt; omega) guards.h
    g := generated_original_cell s.g _ bits.g.val
      bg.2.2.2.1 qg (by have bound := bits.g.isLt; omega) guards.g
    e := generated_original_cell s.e _ bits.e.val
      be.2.2.2.1 qe (by have bound := bits.e.isLt; omega) guards.e
    a := generated_original_cell s.a _ bits.a.val
      ba.2.2.2.1 qa (by have bound := bits.a.isLt; omega) guards.a
    b := generated_original_cell s.b _ bits.b.val
      bb.2.2.2.1 qb (by have bound := bits.b.isLt; omega) guards.b
    low := guards.low
  }

theorem generated_next_bounded (s : NineControl) (input : Fin 19)
    (bits : ReflectedBits) (bounded : NineBounds s) :
    NineBounds (driveNine s input bits).next := by
  obtain ⟨qw, qv, qu, qp, qh, qg, qe, qa, qb⟩ :=
    driven_labels_bounded s input bits bounded
  rcases bounded with ⟨bw, bv, bu, bp, bh, bg, be, ba, bb⟩
  exact ⟨bounded_next_state 1 s.w bw _ bits.w.val
      qw (by have bound := bits.w.isLt; omega),
    bounded_next_state 0 s.v bv _ bits.v.val
      qv (by have bound := bits.v.isLt; omega),
    bounded_next_state 0 s.u bu _ bits.u.val
      qu (by have bound := bits.u.isLt; omega),
    bounded_next_state 1 s.p bp _ bits.p.val
      qp (by have bound := bits.p.isLt; omega),
    bounded_next_state 0 s.h bh _ bits.h.val
      qh (by have bound := bits.h.isLt; omega),
    bounded_next_state 1 s.g bg _ bits.g.val
      qg (by have bound := bits.g.isLt; omega),
    bounded_next_state 0 s.e be _ bits.e.val
      qe (by have bound := bits.e.isLt; omega),
    bounded_next_state 0 s.a ba _ bits.a.val
      qa (by have bound := bits.a.isLt; omega),
    bounded_next_state 0 s.b bb _ bits.b.val
      qb (by have bound := bits.b.isLt; omega)⟩

def cellInput (s next : NineControl) (x : NineLabels) (cell : NineCell s x next) : Fin 19 :=
  ⟨x.w, by have bound := cell.w.1.1; omega⟩

def cellBits (s next : NineControl) (x : NineLabels) (cell : NineCell s x next) :
    ReflectedBits :=
  ⟨⟨next.w.high, by have bound := cell.w.1.2.2.1; omega⟩,
    ⟨next.v.high, by have bound := cell.v.1.2.2.1; omega⟩,
    ⟨next.u.high, by have bound := cell.u.1.2.2.1; omega⟩,
    ⟨next.p.high, by have bound := cell.p.1.2.2.1; omega⟩,
    ⟨next.h.high, by have bound := cell.h.1.2.2.1; omega⟩,
    ⟨next.g.high, by have bound := cell.g.1.2.2.1; omega⟩,
    ⟨next.e.high, by have bound := cell.e.1.2.2.1; omega⟩,
    ⟨next.a.high, by have bound := cell.a.1.2.2.1; omega⟩,
    ⟨next.b.high, by have bound := cell.b.1.2.2.1; omega⟩⟩

/-- Completeness uses the exact reflected bits of the original next node. -/
theorem drive_recovers_cell (s next : NineControl) (x : NineLabels)
    (cell : NineCell s x next) :
    driveNine s (cellInput s next x cell) (cellBits s next x cell) =
      ⟨x, next⟩ := by
  dsimp only [driveNine, cellInput, cellBits]
  simp only [cell.w.2, cell.v.2, cell.u.2, cell.p.2, cell.h.2,
    cell.g.2, cell.e.2, cell.a.2, cell.b.2]
  simp only [← cell.w.1.2.2.2.2, ← cell.v.1.2.2.2.2, ← cell.u.1.2.2.2.2, ← cell.p.1.2.2.2.2, ← cell.h.1.2.2.2.2, ← cell.g.1.2.2.2.2, ← cell.e.1.2.2.2.2, ← cell.a.1.2.2.2.2, ← cell.b.1.2.2.2.2]

theorem original_cell_guards (s next : NineControl) (x : NineLabels)
    (cell : NineCell s x next) :
    DriveGuards s (cellInput s next x cell) (cellBits s next x cell) := by
  have recovered := drive_recovers_cell s next x cell
  refine {
    w := ?_
    v := ?_
    u := ?_
    p := ?_
    h := ?_
    g := ?_
    e := ?_
    a := ?_
    b := ?_
    low := ?_
  }
  · rw [recovered]
    exact cell.w.1.2.2.2.1
  · rw [recovered]
    exact cell.v.1.2.2.2.1
  · rw [recovered]
    exact cell.u.1.2.2.2.1
  · rw [recovered]
    exact cell.p.1.2.2.2.1
  · rw [recovered]
    exact cell.h.1.2.2.2.1
  · rw [recovered]
    exact cell.g.1.2.2.2.1
  · rw [recovered]
    exact cell.e.1.2.2.2.1
  · rw [recovered]
    exact cell.a.1.2.2.2.1
  · rw [recovered]
    exact cell.b.1.2.2.2.1
  · rw [recovered]
    exact cell.low

theorem nine_cell_iff_generated (s next : NineControl) (x : NineLabels)
    (bounded : NineBounds s) :
    NineCell s x next ↔
      ∃ (input : Fin 19) (bits : ReflectedBits),
        DriveGuards s input bits ∧ driveNine s input bits = ⟨x, next⟩ := by
  constructor
  · intro cell
    exact ⟨cellInput s next x cell, cellBits s next x cell,
      original_cell_guards s next x cell, drive_recovers_cell s next x cell⟩
  · rintro ⟨input, bits, guards, recovered⟩
    have cell := generated_nine_cell s input bits bounded guards
    simpa only [recovered] using cell

/-- Whole804440 and the same actual prefix-to-center record remain first.
This is a necessary finite presentation, not a converse to actual196. -/
theorem actual_same_record_generated
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
    NinePrefixToCenterAt L W U K J d e g h p u v w ∧
    ∀ i, 3 ≤ i → i < J / 2 →
      ∃ (input : Fin 19) (bits : ReflectedBits),
        DriveGuards
          (controlAt J (witnessWords L W U K J d e g h p u v w) i) input bits ∧
        driveNine
          (controlAt J (witnessWords L W U K J d e g h p u v w) i) input bits =
          ⟨labelsAt (witnessWords L W U K J d e g h p u v w) i,
           controlAt J (witnessWords L W U K J d e g h p u v w) (i + 1)⟩ ∧
        flagsAt (witnessWords L W U K J d e g h p u v w) (i + 1) =
          tickFlags (flagsAt (witnessWords L W U K J d e g h p u v w) i)
            ((labelsAt (witnessWords L W U K J d e g h p u v w) i).e)
            ((labelsAt (witnessWords L W U K J d e g h p u v w) i).a)
            ((labelsAt (witnessWords L W U K J d e g h p u v w) i).b) := by
  refine ⟨held, path, ?_⟩
  intro i lower upper
  have cell := path.interior i upper
  obtain ⟨input, bits, guards, recovered⟩ :=
    (nine_cell_iff_generated _ _ _
      (path.finite_bounds i lower (by omega))).mp cell.1
  exact ⟨input, bits, guards, recovered, cell.2⟩

/-- A seen-high flag is monotone along the exact relation, including q=9. -/
theorem b_flag_preserved
    (n : Nat) (states : Nat → NineControl) (flags : Nat → HighFlags)
    (labels : Nat → NineLabels)
    (start : (flags 3).b = true)
    (steps : ∀ i, 3 ≤ i → i < n →
      FlaggedNineCell (states i) (flags i) (labels i)
        (states (i + 1)) (flags (i + 1))) :
    ∀ i, 3 ≤ i → i ≤ n → (flags i).b = true := by
  intro i
  induction i with
  | zero => intro lower upper; omega
  | succ i ih =>
    intro lower upper
    by_cases initial : i + 1 = 3
    · simpa only [initial] using start
    · have lowerOld : 3 ≤ i := by omega
      have previous := ih lowerOld (by omega)
      have transition := (steps i lowerOld (by omega)).2
      have projected := congrArg HighFlags.b transition
      simpa [tickFlags, previous] using projected

/-- The second-mode tag stays explicit even when current states coincide. -/
structure CutInputs where
  sigma : Fin 2
  tau : Fin 2
  xi : Fin 2
  rho : Fin 2
  epsilon : Fin 2
  eta : Fin 2
  theta : Fin 2

def CutCompatible (b : CutInputs) : Prop :=
  (b.epsilon.val = 0 ∧ b.eta.val = 1) ∨
  (b.epsilon.val = 1 ∧ b.eta.val = 0) ∨
  (b.epsilon.val = 1 ∧ b.eta.val = 1)

def cutControl (b : CutInputs) : NineControl :=
  ⟨⟨1, b.tau.val, b.xi.val, Int.ofNat (2 - b.tau.val + b.xi.val), true⟩,
    ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨1, 1, b.rho.val, Int.ofNat (8 + b.rho.val), true⟩,
    ⟨0, 0, 1, -1, true⟩, ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, b.epsilon.val, -1, true⟩,
    ⟨0, 0, b.eta.val, -1, true⟩,
    ⟨0, 1, b.theta.val, -1, true⟩⟩

theorem actual_cut_code
    (L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (first : FirstCutControlAt L W U K J d e g h p u v w) :
    ∃ bits : CutInputs,
      CutCompatible bits ∧
      controlAt J (witnessWords L W U K J d e g h p u v w) 3 = cutControl bits ∧
      columnSum w J 1 = 7 + 9 * bits.sigma.val ∧
      columnSum w J 2 = 2 + 9 * bits.tau.val := by
  rcases first.widths with ⟨widthK, widthU, widthW, widthL⟩
  subst K
  subst U
  subst W
  subst L
  obtain ⟨sigma, tau, xi, rho, epsilon, eta, theta,
    sigmaBit, tauBit, xiBit, rhoBit, epsilonBit, etaBit, thetaBit,
    wSecond, wThird, _wLowTwo, _wHighOne, _wLowThree, _wHighTwo,
    wState, vState, uState, pState, hState, gState,
    eState, aState, bState, compatible⟩ := first.cut
  let bits : CutInputs :=
    ⟨⟨sigma, by omega⟩, ⟨tau, by omega⟩, ⟨xi, by omega⟩,
      ⟨rho, by omega⟩, ⟨epsilon, by omega⟩, ⟨eta, by omega⟩, ⟨theta, by omega⟩⟩
  refine ⟨bits, compatible, ?_, wSecond, wThird⟩
  dsimp only [controlAt, witnessWords, cutControl, bits]
  simp only [wState, vState, uState, pState, hState, gState, eState, aState, bState]

inductive CenterParity where
  | even
  | odd

/-- Finished-row coordinates get no invented further transition. -/
def ResidualTerminal (parity : CenterParity) (n : Nat)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) : Prop :=
  match parity with
  | .even =>
    ∃ center : LastFour,
      EvenCenterBlock (states n) (states (n + 1)) (labels n) center
        (flags n) (flags (n + 2))
  | .odd =>
    ∃ (hCenter gCenter : Nat) (last : LastFour),
      OddCenterBlock (states n) (states (n + 1)) (states (n + 2))
        (labels n) hCenter gCenter last (flags n) (flags (n + 2))

/-- Necessary finite projection; no converse to actual196 is supplied. -/
structure ResidualTrace (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags) : Prop where
  room : 3 < n
  start : ∃ bits : CutInputs, CutCompatible bits ∧ states 3 = cutControl bits
  initial_flags : flags 3 = ⟨false, false, true⟩
  bounded : ∀ i, 3 ≤ i → i ≤ n + 2 → NineBounds (states i)
  steps : ∀ i, 3 ≤ i → i < n →
    FlaggedNineCell (states i) (flags i) (labels i) (states (i + 1)) (flags (i + 1))
  terminal : ResidualTerminal parity n states labels flags

/-- This is an unproved closing obligation, not an axiom or exclusion. -/
def ResidualNoAllHigh : Prop :=
  ∀ (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags),
    ResidualTrace n parity states labels flags →
      flags (n + 2) ≠ HighFlags.mk true true true

theorem residual_steps_generated
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags) :
    ∀ i, 3 ≤ i → i < n →
      ∃ (input : Fin 19) (bits : ReflectedBits),
        DriveGuards (states i) input bits ∧
        driveNine (states i) input bits = ⟨labels i, states (i + 1)⟩ ∧
        flags (i + 1) = tickFlags (flags i) (labels i).e (labels i).a (labels i).b := by
  intro i lower upper
  have cell := trace.steps i lower upper
  obtain ⟨input, bits, guards, recovered⟩ :=
    (nine_cell_iff_generated _ _ _ (trace.bounded i lower (by omega))).mp cell.1
  exact ⟨input, bits, guards, recovered, cell.2⟩

theorem residual_b_flag
    (n : Nat) (parity : CenterParity) (states : Nat → NineControl)
    (labels : Nat → NineLabels) (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags) :
    (∀ i, 3 ≤ i → i ≤ n → (flags i).b = true) ∧
      (flags (n + 2)).b = true := by
  have initial : (flags 3).b = true := congrArg HighFlags.b trace.initial_flags
  have carried := b_flag_preserved n states flags labels initial trace.steps
  have lastBefore : (flags n).b = true := carried n (by have := trace.room; omega) (by omega)
  refine ⟨carried, ?_⟩
  cases parity with
  | even =>
    obtain ⟨center, block⟩ := trace.terminal
    have equality := congrArg HighFlags.b block.flags
    simpa [tickFlags, lastBefore] using equality
  | odd =>
    obtain ⟨hCenter, gCenter, last, block⟩ := trace.terminal
    have equality := congrArg HighFlags.b block.flags
    simpa [tickFlags, lastBefore] using equality

theorem actual_residual_trace
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
    NinePrefixToCenterAt L W U K J d e g h p u v w ∧
    ((J = 2 * (J / 2) ∧
      ResidualTrace (J / 2) .even
        (controlAt J (witnessWords L W U K J d e g h p u v w))
        (labelsAt (witnessWords L W U K J d e g h p u v w))
        (flagsAt (witnessWords L W U K J d e g h p u v w))) ∨
     (J = 2 * (J / 2) + 1 ∧
      ResidualTrace (J / 2) .odd
        (controlAt J (witnessWords L W U K J d e g h p u v w))
        (labelsAt (witnessWords L W U K J d e g h p u v w))
        (flagsAt (witnessWords L W U K J d e g h p u v w)))) := by
  obtain ⟨bits, compatible, start, _second, _third⟩ :=
    actual_cut_code L W U K J d e g h p u v w path.first
  let q := witnessWords L W U K J d e g h p u v w
  have build : ∀ (parity : CenterParity),
      ResidualTerminal parity (J / 2) (controlAt J q) (labelsAt q) (flagsAt q) →
      ResidualTrace (J / 2) parity (controlAt J q) (labelsAt q) (flagsAt q) := by
    intro parity terminal
    exact {
      room := path.first.room
      start := ⟨bits, compatible, start⟩
      initial_flags := path.initial_flags
      bounded := path.finite_bounds
      steps := fun i _lower upper => path.interior i upper
      terminal := terminal
    }
  refine ⟨held, path, ?_⟩
  rcases path.terminal with even | odd
  · exact Or.inl ⟨even.1, build .even ⟨lastAt q (J / 2 + 1), even.2⟩⟩
  · exact Or.inr ⟨odd.1, build .odd
      ⟨columnSum h U (J / 2 + 1), columnSum g W (J / 2 + 1),
        lastAt q (J / 2 + 1), odd.2⟩⟩

#print axioms ReflectedBits
#print axioms DrivenCell
#print axioms driveNine
#print axioms DriveGuards
#print axioms bounded_emit
#print axioms bounded_next_state
#print axioms generated_original_cell
#print axioms driven_labels_bounded
#print axioms generated_nine_cell
#print axioms generated_next_bounded
#print axioms cellInput
#print axioms cellBits
#print axioms drive_recovers_cell
#print axioms original_cell_guards
#print axioms nine_cell_iff_generated
#print axioms actual_same_record_generated
#print axioms b_flag_preserved

#print axioms CutInputs
#print axioms CutCompatible
#print axioms cutControl
#print axioms actual_cut_code
#print axioms CenterParity
#print axioms ResidualTerminal
#print axioms ResidualTrace
#print axioms ResidualNoAllHigh
#print axioms residual_steps_generated
#print axioms residual_b_flag
#print axioms actual_residual_trace

end Direct196Nongrowth.KFourNineMapResidualRelation
