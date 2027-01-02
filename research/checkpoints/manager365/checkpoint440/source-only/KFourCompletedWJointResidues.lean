import P196.Direct196Nongrowth.KFourCompletedPrefixPhaseRestriction

/-!
The first actual W residue after both original cells3/4.
All unforced sigma/tau/xi choices remain; rho=1 is derived from the genuine
P9 ordinary/reflected/delay equations. No suffix1 premise is used.
SOURCE_ONLY_UNCOMPILED. No search, enumeration, fixture or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWJointResidues

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open P196.Direct196Overflow.Population
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourJointPhaseElevenTransport
open Direct196Nongrowth.KFourCompletedPrefixPhaseRestriction

open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory

set_option autoImplicit false
set_option Elab.async false

/- Literal private5dc/675 scalar donor, copied instead of importing its private name. -/
private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

theorem completed_two_cell_w_profile
    (bits : CutInputs) (compatible : CutCompatible bits)
    (x y : NineLabels) (middle : NineControl)
    (first : NineCell (cutControl bits) x middle)
    (second : NineCell middle y completedControl) :
    NineCell (cutControl bits) x middle ∧
    NineCell middle y completedControl ∧
    bits.rho.val = 1 ∧
    x.w = 1 + 9 * bits.xi.val ∧ y.w = 8 ∧
    x.v = 3 ∧ y.v = 9 ∧ x.u = 8 ∧ y.u = 9 ∧
    x.p = 17 ∧ y.p = 9 ∧ x.h = 17 ∧ y.h = 7 ∧
    middle.w.low = bits.xi.val ∧ middle.w.high = 0 ∧
    middle.w.delay.toNat + bits.xi.val = 1 ∧
    middle.v.low = 0 ∧ middle.v.high = 1 ∧
    middle.u.low = 0 ∧ middle.u.high = 1 ∧
    middle.p.low = 1 ∧ middle.p.high = 0 ∧ middle.p.delay.toNat = 7 ∧
    middle.h.low = 1 ∧ middle.h.high = 0 := by
  have lower := completed_two_cell_prefix bits compatible x y middle first second
  have xG : x.g = 14 := lower.2.2.1
  have yG : y.g = 16 := lower.2.2.2.1
  obtain ⟨hx, hh, hr0, he0, hl0⟩ :=
    cell_data (cutControl bits).h middle.h x.h x.g first.h
  obtain ⟨hy, _hh1, hr1, he1, hl1⟩ :=
    cell_data middle.h completedControl.h y.h y.g second.h
  dsimp [cutControl] at hr0 hl0
  dsimp [completedControl] at hr1 hl1
  simp [cutControl, emit] at he0
  have hFlat : middle.h.overflow = 0 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.h.1.2.2.2.2
  simp [completedControl, emit, hFlat] at he1
  have hLowBound : middle.h.low ≤ 1 := by omega
  have hPorts : middle.h.low = 1 ∧ middle.h.high = 0 ∧ y.h = 7 := by omega
  have xH : x.h = 17 := by omega

  obtain ⟨px, ph, pr0, pe0, pl0⟩ :=
    cell_data (cutControl bits).p middle.p x.p x.h first.p
  obtain ⟨py, _ph1, pr1, pe1, pl1⟩ :=
    cell_data middle.p completedControl.p y.p y.h second.p
  dsimp [cutControl] at pr0 pl0
  dsimp [completedControl] at pr1 pl1
  have pGrow : middle.p.overflow = 1 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.p.1.2.2.2.2
  have pDelay0 : middle.p.delay.toNat = (x.p + middle.p.high) % 10 := by
    have natural := congrArg Int.toNat (congrArg State.delay first.p.1.2.2.2.2)
    simpa [nextState, cutControl] using natural
  have pDelay1 : 9 = y.p % 10 := by
    have natural := congrArg Int.toNat (congrArg State.delay second.p.1.2.2.2.2)
    simpa [nextState, completedControl, pGrow] using natural
  simp [completedControl, emit, pGrow] at pe1
  have pLowBound : middle.p.low ≤ 1 := by omega
  have yP : y.p = 9 := by omega
  have pPorts : middle.p.low = 1 ∧ middle.p.high = 0 ∧
      middle.p.delay.toNat = 7 := by omega
  have xP : x.p = 17 := by omega
  have rhoOne : bits.rho.val = 1 := by omega

  obtain ⟨ux, uh, ur0, ue0, ul0⟩ :=
    cell_data (cutControl bits).u middle.u x.u x.p first.u
  obtain ⟨uy, _uh1, ur1, ue1, ul1⟩ :=
    cell_data middle.u completedControl.u y.u y.p second.u
  dsimp [cutControl] at ur0 ul0
  dsimp [completedControl] at ur1 ul1
  simp [cutControl, emit] at ue0
  have uFirst : x.u = 8 ∧ middle.u.low = 0 ∧ middle.u.high = 1 := by omega
  have yU : y.u = 9 := by omega

  obtain ⟨vx, vh, vr0, ve0, vl0⟩ :=
    cell_data (cutControl bits).v middle.v x.v x.u first.v
  obtain ⟨vy, _vh1, vr1, ve1, vl1⟩ :=
    cell_data middle.v completedControl.v y.v y.u second.v
  dsimp [cutControl] at vr0 vl0
  dsimp [completedControl] at vr1 vl1
  simp [cutControl, emit] at ve0
  have vFirst : x.v = 3 ∧ middle.v.low = 0 ∧ middle.v.high = 1 := by omega
  have yV : y.v = 9 := by omega

  obtain ⟨wx, wh, wr0, we0, wl0⟩ :=
    cell_data (cutControl bits).w middle.w x.w x.v first.w
  obtain ⟨wy, _wh1, wr1, we1, wl1⟩ :=
    cell_data middle.w completedControl.w y.w y.v second.w
  dsimp [cutControl] at wr0 wl0
  dsimp [completedControl] at wr1 wl1
  have wGrow : middle.w.overflow = 1 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.w.1.2.2.2.2
  have wDelay0 : middle.w.delay.toNat = (x.w + middle.w.high) % 10 := by
    have natural := congrArg Int.toNat (congrArg State.delay first.w.1.2.2.2.2)
    simpa [nextState, cutControl] using natural
  have wDelay1 : 8 = y.w % 10 := by
    have natural := congrArg Int.toNat (congrArg State.delay second.w.1.2.2.2.2)
    simpa [nextState, completedControl, wGrow] using natural
  simp [completedControl, emit, wGrow] at we1
  have tauBit := bits.tau.isLt
  have xiBit := bits.xi.isLt
  have wLowBound : middle.w.low ≤ 1 := by omega
  have yW : y.w = 8 := by omega
  have wHigh : middle.w.high = 0 := by omega
  have wBalance : middle.w.low + middle.w.delay.toNat = 1 := by omega
  have wLow : middle.w.low = bits.xi.val := by omega
  have xW : x.w = 1 + 9 * bits.xi.val := by omega
  refine ⟨first, second, ?_⟩
  omega

def wTailValue (J : Nat) (w : Nat → Nat) : Nat :=
  value (fun i => columnSum w J (5 + i)) (J / 2 - 5)

def wPrefixResidue (bits : CutInputs) : Nat :=
  3 + 2 * bits.sigma.val + 9 * bits.tau.val + 2 * bits.xi.val

/-- The actual cut3 supplier aligns sigma with W1; a fresh trace.start witness
alone would not retain that alignment because sigma is absent from cutControl. -/
structure ActualWPrefixAt
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs) : Prop where
  original : JointActualAt t L W U K J d e g h p u v w
  alias : CompletedAliasNineAt (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w))
  compatible : CutCompatible bits
  cut : controlAt J (witnessWords L W U K J d e g h p u v w) 3 = cutControl bits
  rho_one : bits.rho.val = 1
  head : columnSum w J 0 = 12
  second : columnSum w J 1 = 7 + 9 * bits.sigma.val
  third : columnSum w J 2 = 2 + 9 * bits.tau.val
  fourth : columnSum w J 3 = 1 + 9 * bits.xi.val
  fifth : columnSum w J 4 = 8
  prefix_mass : wordSum (columnSum w J) 5 =
    30 + 9 * (bits.sigma.val + bits.tau.val + bits.xi.val)
  prefix_residue : value (columnSum w J) 5 % 11 = wPrefixResidue bits % 11

theorem actual_w_completed_prefix
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (given : JointActualAt t L W U K J d e g h p u v w)
    (parity : CenterParity)
    (alias : CompletedAliasNineAt (J / 2) parity
      (controlAt J (witnessWords L W U K J d e g h p u v w))
      (labelsAt (witnessWords L W U K J d e g h p u v w))
      (flagsAt (witnessWords L W U K J d e g h p u v w))) :
    JointActualAt t L W U K J d e g h p u v w ∧
      ∃ bits : CutInputs, ActualWPrefixAt t L W U K J d e g h p u v w parity bits := by
  obtain ⟨bits, compatible, start, secondW, thirdW⟩ :=
    actual_cut_code L W U K J d e g h p u v w given.path.first
  have parent := alias.retained.1
  have trace := parent.retained.1
  have room := parent.room
  have entry := parent.retained.2.1
  have first := (trace.steps 3 (by omega) (by omega)).1
  have second := (trace.steps 4 (by omega) (by omega)).1
  change NineCell
    (controlAt J (witnessWords L W U K J d e g h p u v w) 3)
    (labelsAt (witnessWords L W U K J d e g h p u v w) 3)
    (controlAt J (witnessWords L W U K J d e g h p u v w) 4) at first
  change NineCell
    (controlAt J (witnessWords L W U K J d e g h p u v w) 4)
    (labelsAt (witnessWords L W U K J d e g h p u v w) 4)
    (controlAt J (witnessWords L W U K J d e g h p u v w) 5) at second
  rw [start] at first
  rw [entry] at second
  have profile := completed_two_cell_w_profile bits compatible
    (labelsAt (witnessWords L W U K J d e g h p u v w) 3)
    (labelsAt (witnessWords L W U K J d e g h p u v w) 4)
    (controlAt J (witnessWords L W U K J d e g h p u v w) 4) first second
  have rhoOne := profile.2.2.1
  have fourthW : columnSum w J 3 = 1 + 9 * bits.xi.val := profile.2.2.2.1
  have fifthW : columnSum w J 4 = 8 := profile.2.2.2.2.1
  have headW := given.earlier.head
  have mass : wordSum (columnSum w J) 5 =
      30 + 9 * (bits.sigma.val + bits.tau.val + bits.xi.val) := by
    simp only [wordSum, headW, secondW, thirdW, fourthW, fifthW]
    omega
  have weighted : value (columnSum w J) 5 % 11 = wPrefixResidue bits % 11 := by
    simp only [value, headW, secondW, thirdW, fourthW, fifthW, wPrefixResidue]
    omega
  exact ⟨given, bits, given, alias, compatible, start, rhoOne, headW,
    secondW, thirdW, fourthW, fifthW, mass, weighted⟩

/- Literal two half-mass donors from3f230; their private original names are
not treated as imported public declarations. -/
private theorem column_mass_even (d : Nat → Nat) (n : Nat) :
    wordSum (columnSum d (2 * n)) (2 * n) =
      2 * wordSum (columnSum d (2 * n)) n := by
  let q := columnSum d (2 * n)
  have tail : wordSum (fun i => q (n + i)) n = wordSum (reflected q n) n := by
    apply wordSum_congr
    intro i hi
    calc
      q (n + i) = q (2 * n - 1 - (n + i)) :=
        columnSum_symmetric d (2 * n) (n + i) (by omega)
      _ = q (n - 1 - i) := congrArg q (by omega)
      _ = reflected q n i := rfl
  have split := DecimalUnboundedMass.wordSum_split q n n
  rw [show n + n = 2 * n by omega, tail, wordSum_reflected] at split
  change wordSum q (2 * n) = 2 * wordSum q n
  omega

private theorem column_mass_odd (d : Nat → Nat) (n : Nat) :
    wordSum (columnSum d (2 * n + 1)) (2 * n + 1) =
      2 * wordSum (columnSum d (2 * n + 1)) n +
        columnSum d (2 * n + 1) n := by
  let q := columnSum d (2 * n + 1)
  have tail : wordSum (fun i => q (n + 1 + i)) n = wordSum (reflected q n) n := by
    apply wordSum_congr
    intro i hi
    calc
      q (n + 1 + i) = q (2 * n + 1 - 1 - (n + 1 + i)) :=
        columnSum_symmetric d (2 * n + 1) (n + 1 + i) (by omega)
      _ = q (n - 1 - i) := congrArg q (by omega)
      _ = reflected q n i := rfl
  have split := DecimalUnboundedMass.wordSum_split q (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by omega, tail, wordSum_reflected] at split
  have head : wordSum q (n + 1) = wordSum q n + q n := rfl
  change wordSum q (2 * n + 1) = 2 * wordSum q n + q n
  omega

private theorem power_nine (n : Nat) : 10 ^ n % 9 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    decide

private theorem value_mass_nine (q : Nat → Nat) (n : Nat) :
    value q n % 9 = wordSum q n % 9 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value, wordSum, Nat.add_mod, Nat.mul_mod, ih, power_nine,
      Nat.mul_one, Nat.mod_mod]

/-- These are conditions on the SAME actual tail value. The even original
digit-half and the odd true center digit are retained literally. -/
def FirstWJointConditions (t J : Nat) (w : Nat → Nat) (bits : CutInputs) : Prop :=
  (J = 2 * (J / 2) ∧
    (wTailValue J w + 3) % 9 = phase (t - 9) % 9 ∧
    (wTailValue J w + 2 * value w (J / 2)) % 11 = wPrefixResidue bits % 11) ∨
  (J = 2 * (J / 2) + 1 ∧
    columnSum w J (J / 2) = 2 * w (J / 2) ∧
    (wTailValue J w + w (J / 2) + 3) % 9 = phase (t - 9) % 9 ∧
    wTailValue J w % 11 =
      (wPrefixResidue bits + w (J / 2) * 10 ^ (J / 2)) % 11)

theorem actual_first_w_joint_conditions
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
      FirstWJointConditions t J w bits := by
  have widthRoom := given.original.late_width
  have room : 5 ≤ J / 2 := by omega
  have prefixMass := given.prefix_mass
  have prefixResidue := given.prefix_residue
  have phaseMass := given.original.w_phase
  have tailNine := value_mass_nine (fun i => columnSum w J (5 + i)) (J / 2 - 5)
  change wTailValue J w % 9 =
    wordSum (fun i => columnSum w J (5 + i)) (J / 2 - 5) % 9 at tailNine
  have split := DecimalUnboundedMass.wordSum_split (columnSum w J) 5 (J / 2 - 5)
  rw [show 5 + (J / 2 - 5) = J / 2 by omega] at split
  refine ⟨given, ?_⟩
  rcases given.original.w_paired with even | odd
  · have full : wordSum (columnSum w J) J =
        2 * wordSum (columnSum w J) (J / 2) := by
      simpa only [← even.1] using column_mass_even w (J / 2)
    have nine : (wTailValue J w + 3) % 9 = phase (t - 9) % 9 := by omega
    have rawEleven := even.2 5 room
    change (value (columnSum w J) 5 + 100000 * wTailValue J w) % 11 =
      (2 * value w (J / 2)) % 11 at rawEleven
    have eleven :
        (wTailValue J w + 2 * value w (J / 2)) % 11 =
          wPrefixResidue bits % 11 := by omega
    exact Or.inl ⟨even.1, nine, eleven⟩
  · have full : wordSum (columnSum w J) J =
        2 * wordSum (columnSum w J) (J / 2) + columnSum w J (J / 2) := by
      simpa only [← odd.1] using column_mass_odd w (J / 2)
    have center := odd.2.1
    have nine :
        (wTailValue J w + w (J / 2) + 3) % 9 = phase (t - 9) % 9 := by omega
    have rawEleven := odd.2.2 5 room
    change (value (columnSum w J) 5 + 100000 * wTailValue J w +
      w (J / 2) * 10 ^ (J / 2)) % 11 = 0 at rawEleven
    have eleven :
        wTailValue J w % 11 =
          (wPrefixResidue bits + w (J / 2) * 10 ^ (J / 2)) % 11 := by omega
    exact Or.inr ⟨odd.1, center, nine, eleven⟩

/-- Scalar residue lifts only. No coefficient word, NineCell continuation,
genuine terminal, canonical row or actual196 membership is constructed. -/
theorem abstract_tail_residue_lifts (a b lift : Nat) :
    (55 * a + 45 * b + 99 * lift) % 9 = a % 9 ∧
    (55 * a + 45 * b + 99 * lift) % 11 = b % 11 ∧
    55 * a + 45 * b + 99 * (lift + 1) =
      (55 * a + 45 * b + 99 * lift) + 99 := by
  omega

theorem same_alias_first_w_conditions
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (given : JointActualAt t L W U K J d e g h p u v w)
    (parity : CenterParity)
    (alias : CompletedAliasNineAt (J / 2) parity
      (controlAt J (witnessWords L W U K J d e g h p u v w))
      (labelsAt (witnessWords L W U K J d e g h p u v w))
      (flagsAt (witnessWords L W U K J d e g h p u v w))) :
    JointActualAt t L W U K J d e g h p u v w ∧
    CompletedAliasNineAt (J / 2) parity
      (controlAt J (witnessWords L W U K J d e g h p u v w))
      (labelsAt (witnessWords L W U K J d e g h p u v w))
      (flagsAt (witnessWords L W U K J d e g h p u v w)) ∧
    ∃ bits : CutInputs,
      ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
      FirstWJointConditions t J w bits := by
  obtain ⟨same, bits, prefixRecord⟩ :=
    actual_w_completed_prefix t L W U K J d e g h p u v w given parity alias
  exact ⟨same, alias, bits,
    actual_first_w_joint_conditions t L W U K J d e g h p u v w
      parity bits prefixRecord⟩

/-- Exact original27-binder attachment. Existing witness selection is used once;
the new residue conditions apply only to the SAME retained alias subcase. -/
theorem actual_original16_first_w_conditions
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
            FirstWJointConditions t J w bits) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint⟩ :=
      actual_original16_joint_transport t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  exact (same_alias_first_w_conditions t L W U K J d e g h p u v w
    joint parity alias).2.2

end Direct196Nongrowth.KFourCompletedWJointResidues
