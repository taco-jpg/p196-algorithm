import P196.Direct196Nongrowth.KFourJointPhaseElevenTransport

/-!
The exact two original cells preceding completedControl determine E3=5,E4=12.
No global-first-high premise, selected bit, sampled path, or suffix residue is
assumed. The actual prefix mass23 implies suffix residue is NOT1 under the
actual nonzero seed phase. It does not exclude the completed-alias branch.
SOURCE_ONLY_UNCOMPILED; no transition generation, search or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedPrefixPhaseRestriction

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open P196.Direct196Overflow.Population
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourCompletedGammaZeroTransfer
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourJointPhaseElevenTransport

set_option autoImplicit false
set_option Elab.async false

/- Literal private scalar donor from selected5dc8. -/
private theorem cell_data (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y) :
    x ≤ 18 ∧ next.high ≤ 1 ∧ (x + next.high) / 10 = s.high ∧
      emit s x next.high = y ∧ next.low = (x + s.low) / 10 := by
  exact ⟨cell.1.1, cell.1.2.2.1, cell.1.2.2.2.1, cell.2,
    by simpa [nextState] using congrArg State.low cell.1.2.2.2.2⟩

/-- Both whole original cells remain first. Sigma/tau/xi/rho are not selected. -/
theorem completed_two_cell_prefix
    (bits : CutInputs) (compatible : CutCompatible bits)
    (x y : NineLabels) (middle : NineControl)
    (first : NineCell (cutControl bits) x middle)
    (second : NineCell middle y completedControl) :
    NineCell (cutControl bits) x middle ∧
    NineCell middle y completedControl ∧
    x.g = 14 ∧ y.g = 16 ∧ x.e = 5 ∧ y.e = 12 ∧
    x.a = 11 ∧ x.b = 2 ∧ x.d = 6 ∧
    y.a = 4 ∧ y.b = 10 ∧ y.d = 1 ∧
    bits.epsilon.val = 0 ∧ bits.eta.val = 1 ∧ bits.theta.val = 0 ∧
    middle.g.low = 1 ∧ middle.g.high = 1 ∧ middle.g.delay.toNat = 5 ∧
    middle.e.low = 0 ∧ middle.e.high = 1 ∧
    middle.a.low = 1 ∧ middle.a.high = 0 ∧
    middle.b.low = 0 ∧ middle.b.high = 1 := by
  obtain ⟨gx, gh, gr0, ge0, gl0⟩ :=
    cell_data (cutControl bits).g middle.g x.g x.e first.g
  obtain ⟨gy, _gh1, gr1, ge1, gl1⟩ :=
    cell_data middle.g completedControl.g y.g y.e second.g
  dsimp [cutControl] at gr0 gl0
  dsimp [completedControl] at gr1 gl1
  simp [cutControl, emit] at ge0
  have middleGrowing : middle.g.overflow = 1 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.g.1.2.2.2.2
  have delay0 : middle.g.delay.toNat = (x.g + middle.g.high) % 10 := by
    have natural := congrArg Int.toNat (congrArg State.delay first.g.1.2.2.2.2)
    simpa [nextState, cutControl] using natural
  have delay1 : 7 = (y.g + 1) % 10 := by
    have natural := congrArg Int.toNat (congrArg State.delay second.g.1.2.2.2.2)
    simpa [nextState, completedControl, middleGrowing] using natural
  simp [completedControl, emit, middleGrowing] at ge1
  have gLow : middle.g.low = 1 := by omega
  have gSixteen : y.g = 16 := by omega
  have gHigh : middle.g.high = 1 := by omega
  have eBound : x.e ≤ 9 := by omega
  have gDelay : middle.g.delay.toNat = x.e := by omega
  have eShift : y.e = x.e + 7 := by omega

  obtain ⟨ex, eh, er0, ee0, el0⟩ :=
    cell_data (cutControl bits).e middle.e x.e x.a first.e
  obtain ⟨ey, _eh1, er1, ee1, el1⟩ :=
    cell_data middle.e completedControl.e y.e y.a second.e
  obtain ⟨ax, ah, ar0, ae0, al0⟩ :=
    cell_data (cutControl bits).a middle.a x.a x.b first.a
  obtain ⟨ay, _ah1, ar1, ae1, al1⟩ :=
    cell_data middle.a completedControl.a y.a y.b second.a
  obtain ⟨bx, bh, br0, be0, bl0⟩ :=
    cell_data (cutControl bits).b middle.b x.b x.d first.b
  obtain ⟨byBound, _bh1, br1, be1, bl1⟩ :=
    cell_data middle.b completedControl.b y.b y.d second.b
  dsimp [cutControl] at er0 el0 ar0 al0 br0 bl0
  dsimp [completedControl] at er1 el1 ar1 al1 br1 bl1
  simp [cutControl, emit] at ee0 ae0 be0
  have eFlat : middle.e.overflow = 0 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.e.1.2.2.2.2
  have aFlat : middle.a.overflow = 0 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.a.1.2.2.2.2
  have bFlat : middle.b.overflow = 0 := by
    simpa [nextState, cutControl] using congrArg State.overflow first.b.1.2.2.2.2
  simp [completedControl, emit, eFlat] at ee1
  simp [completedControl, emit, aFlat] at ae1
  simp [completedControl, emit, bFlat] at be1
  have dFirst := first.low
  have dSecond := second.low

  have eLow : middle.e.low = 0 := by omega
  have eHigh : middle.e.high = 1 := by omega
  have aSecondBalance : y.a + 20 = 2 * y.e := by omega
  have aSecondBound : y.a ≤ 9 := by omega
  have aSecondEvenBound : y.a ≤ 8 := by omega
  have eFirstBound : x.e ≤ 7 := by omega
  have epsilonZero : bits.epsilon.val = 0 := by omega
  have compatibility := compatible
  unfold CutCompatible at compatibility
  have etaOne : bits.eta.val = 1 := by omega
  have aHigh : middle.a.high = 0 := by omega
  have aFirst : x.a = 2 * x.e + 1 := by omega
  have aLow : middle.a.low = 1 := by omega
  have eFirstLower : 5 ≤ x.e := by omega
  have bSecond : y.b = 2 * y.a + 2 := by omega
  have bHigh : middle.b.high = 1 := by omega
  have dSecondBalance : y.d + 20 = 2 * y.b + middle.b.low + 1 := by omega
  have eFirstUpper : x.e ≤ 6 := by omega
  have bFirst : x.b + 20 = 2 * x.a := by omega
  have bFirstBound : x.b ≤ 6 := by omega
  have dFirstBalance : x.d = 2 * x.b + 2 := by omega
  have eFive : x.e = 5 := by omega
  have thetaZero : bits.theta.val = 0 := by omega
  have bLow : middle.b.low = 0 := by omega
  refine ⟨first, second, ?_⟩
  omega

/-- The two cells are the original indices3 and4; no new occurrence is selected. -/
theorem residual_completed_prefix
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags)
    (room : 5 ≤ n) (entry : states 5 = completedControl) :
    ResidualTrace n parity states labels flags ∧ states 5 = completedControl ∧
      (labels 3).e = 5 ∧ (labels 4).e = 12 := by
  obtain ⟨bits, compatible, start⟩ := trace.start
  have first := (trace.steps 3 (by omega) (by omega)).1
  have second := (trace.steps 4 (by omega) (by omega)).1
  change NineCell (states 3) (labels 3) (states 4) at first
  change NineCell (states 4) (labels 4) (states 5) at second
  rw [start] at first
  rw [entry] at second
  have profile := completed_two_cell_prefix bits compatible
    (labels 3) (labels 4) (states 4) first second
  exact ⟨trace, entry, profile.2.2.2.2.1, profile.2.2.2.2.2.1⟩

/-- Actual E0/E1/E2 are supplied by the unchanged original joint record. -/
theorem actual_alias_prefix_mass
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
    wordSum (columnSum e L) 5 = 23 := by
  have parent := alias.retained.1
  have supplied := residual_completed_prefix (J / 2) parity
    (controlAt J (witnessWords L W U K J d e g h p u v w))
    (labelsAt (witnessWords L W U K J d e g h p u v w))
    (flagsAt (witnessWords L W U K J d e g h p u v w))
    parent.retained.1 (by have room := parent.room; omega) parent.retained.2.1
  have three : columnSum e L 3 = 5 := supplied.2.2.1
  have four : columnSum e L 4 = 12 := supplied.2.2.2
  have before := given.e_prefix_three
  refine ⟨given, alias, ?_⟩
  change wordSum (columnSum e L) 3 + columnSum e L 3 + columnSum e L 4 = 23
  omega

/-- This is a necessary NON-target residue. It is not an alias exclusion. -/
theorem actual_alias_suffix_not_one
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (given : JointActualAt t L W U K J d e g h p u v w) :
    JointActualAt t L W U K J d e g h p u v w ∧
    ((J = 2 * (J / 2) ∧
      ∀ alias : CompletedAliasNineAt (J / 2) .even
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)),
        wordSum (columnSum e L) 5 = 23 ∧
        eSuffixMass .even (J / 2) 10 (columnSum e L) % 3 ≠ 1) ∨
     (J = 2 * (J / 2) + 1 ∧
      ∀ alias : CompletedAliasNineAt (J / 2) .odd
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)),
        wordSum (columnSum e L) 5 = 23 ∧
        eSuffixMass .odd (J / 2) 10 (columnSum e L) % 3 ≠ 1)) := by
  have reduced := congrArg (fun x : Nat => x % 3) given.e_phase
  have phaseThree : wordSum (columnSum e L) L % 3 =
      (2 * phase (t - 9)) % 3 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using reduced
  have nonzero := given.e_nonzero_three
  have forbidden : (phase (t - 9) + 2) % 3 ≠ 2 := by omega
  have transport := joint_alias_suffix_target_iff t L W U K J d e g h p u v w given
  refine ⟨given, ?_⟩
  rcases transport.2 with even | odd
  · refine Or.inl ⟨even.1, ?_⟩
    intro alias
    have mass := (actual_alias_prefix_mass t L W U K J d e g h p u v w
      given .even alias).2.2
    refine ⟨mass, ?_⟩
    intro wrong
    have condition := (even.2 alias).2.mp wrong
    rw [mass] at condition
    omega
  · refine Or.inr ⟨odd.1, ?_⟩
    intro alias
    have mass := (actual_alias_prefix_mass t L W U K J d e g h p u v w
      given .odd alias).2.2
    refine ⟨mass, ?_⟩
    intro wrong
    have condition := (odd.2 alias).2.mp wrong
    rw [mass] at condition
    omega

end Direct196Nongrowth.KFourCompletedPrefixPhaseRestriction
