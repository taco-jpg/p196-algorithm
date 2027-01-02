import P196.Direct196Nongrowth.KFourCompletedWOddSuffix
import P196.Direct196Nongrowth.KFourNineMapAffineMassTransfer
import P196.Agent107FoldedTransducer.Agent107TransducerPath

/-!
Carry disagreement in the actual flat predecessor of the SAME K4 row W.
Even output pairs swap the folded boundary ports. Odd output pairs toggle
agreement except for the genuine source-coefficient9 alias, which preserves
an already unequal pair. No coefficient9 branch is discarded by assumption.

The selected odd witness is retained. A second odd pair or a genuine
odd-width center defect is the intended actual endpoint.
SOURCE_ONLY_UNCOMPILED. No enumeration, search, or native execution.
-/
namespace Direct196Nongrowth.KFourCompletedWBoundaryDefect

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapAffineMassTransfer
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourJointPhaseElevenTransport
open Direct196Nongrowth.KFourCompletedWJointResidues
open Direct196Nongrowth.KFourCompletedWOddSuffix
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory

set_option autoImplicit false
set_option Elab.async false

/-- The whole original cell is first. The exceptional branch is a source
coefficient9 with output9 and unchanged, unequal boundary ports. -/
def FlatBoundaryStep
    (s : State) (x : Nat) (next : State) (y : Nat) : Prop :=
  OriginalCell s x next y ∧
    ((y % 2 = 0 ∧ next.low = s.high ∧ next.high = s.low) ∨
     (y % 2 = 1 ∧
       ((x ≠ 9 ∧ next.low = s.high ∧ s.low + next.high = 1) ∨
        (x = 9 ∧ y = 9 ∧ s.low + s.high = 1 ∧
          next.low = s.low ∧ next.high = s.high))))

/-- Exact port transport from the original quotient and emit equations.
The existing affine identity is used only as its pointwise equality. -/
theorem original_flat_boundary_step
    (s next : State) (x y : Nat)
    (cell : OriginalCell s x next y)
    (flat : s.overflow = 0) (lowBit : s.low ≤ 1) :
    FlatBoundaryStep s x next y := by
  have inputBound := cell.1.1
  have nextHighBit := cell.1.2.2.1
  have ordinary : next.low = (x + s.low) / 10 := by
    simpa [nextState] using congrArg State.low cell.1.2.2.2.2
  have reflected : (x + next.high) / 10 = s.high := cell.1.2.2.2.1
  have nextFlat : next.overflow = 0 := by
    simpa [nextState, flat] using congrArg State.overflow cell.1.2.2.2.2
  have affine := original_cell_affine s next x y cell
  unfold CellAffine potentialPositive potentialNegative pairCharge at affine
  simp only [delayMass, flat, nextFlat, if_true, Nat.add_zero] at affine
  refine ⟨cell, ?_⟩
  by_cases even : y % 2 = 0
  · left
    have equalIn : next.high = s.low := by omega
    exact ⟨even, by omega, equalIn⟩
  · right
    have odd : y % 2 = 1 := by
      have bound := Nat.mod_lt y (by decide : 0 < 2)
      omega
    refine ⟨odd, ?_⟩
    have oppositeIn : s.low + next.high = 1 := by omega
    by_cases neutral : x = 9
    · right
      exact ⟨neutral, by omega, by omega, by omega, by omega⟩
    · left
      exact ⟨neutral, by omega, oppositeIn⟩

private theorem even_boundary_swap
    (s next : State) (x y : Nat)
    (step : FlatBoundaryStep s x next y) (even : y % 2 = 0) :
    next.low = s.high ∧ next.high = s.low := by
  rcases step.2 with sameParity | oppositeParity
  · exact sameParity.2
  · have odd := oppositeParity.1
    omega

/-- From equal boundary ports an odd output cannot be the neutral9
source alias. The same ordinary port is retained and the reflected port
becomes complementary. -/
private theorem odd_boundary_birth
    (s next : State) (x y : Nat)
    (step : FlatBoundaryStep s x next y) (odd : y % 2 = 1)
    (aligned : s.low = s.high) :
    x ≠ 9 ∧ next.low = s.low ∧ s.low + next.high = 1 ∧
      next.low ≠ next.high := by
  rcases step.2 with sameParity | oppositeParity
  · have even := sameParity.1
    omega
  · rcases oppositeParity.2 with ordinary | neutral
    · exact ⟨ordinary.1, by omega, ordinary.2.2, by omega⟩
    · have opposite := neutral.2.2.1
      omega

/-- No second-odd or all-even premise is added. If no other odd output
exists, the retained i is itself the first odd occurrence; even cells
before and after it carry the exact agreement/disagreement induction. -/
theorem flat_path_other_odd_or_defect
    (n i : Nat) (states : Nat → State) (input output : Nat → Nat)
    (origin : (states 0).low = (states 0).high)
    (steps : ∀ j, j < n →
      FlatBoundaryStep (states j) (input j) (states (j + 1)) (output j))
    (inside : i < n) (odd : output i % 2 = 1) :
    (∃ j : Nat, j < n ∧ j ≠ i ∧ output j % 2 = 1) ∨
    (input i ≠ 9 ∧
      (states i).low = (states i).high ∧
      (states (i + 1)).low = (states i).low ∧
      (states i).low + (states (i + 1)).high = 1 ∧
      (states n).low ≠ (states n).high) := by
  by_cases another : ∃ j : Nat, j < n ∧ j ≠ i ∧ output j % 2 = 1
  · exact Or.inl another
  have evenOther : ∀ j, j < n → j ≠ i → output j % 2 = 0 := by
    intro j hj different
    have noOdd : output j % 2 ≠ 1 := by
      intro oddAt
      exact another ⟨j, hj, different, oddAt⟩
    have bound := Nat.mod_lt (output j) (by decide : 0 < 2)
    omega
  have before : ∀ j, j ≤ i → (states j).low = (states j).high := by
    intro j
    induction j with
    | zero =>
        intro _
        exact origin
    | succ j ih =>
        intro room
        have aligned := ih (by omega)
        have swap := even_boundary_swap (states j) (states (j + 1))
          (input j) (output j) (steps j (by omega))
          (evenOther j (by omega) (by omega))
        exact swap.1.trans (aligned.symm.trans swap.2.symm)
  have atSelected := before i (Nat.le_refl i)
  have birth := odd_boundary_birth (states i) (states (i + 1))
    (input i) (output i) (steps i inside) odd atSelected
  have tail : ∀ distance, i + 1 + distance ≤ n →
      (states (i + 1 + distance)).low ≠
        (states (i + 1 + distance)).high := by
    intro distance
    induction distance with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using birth.2.2.2
    | succ distance ih =>
        intro room
        have swap := even_boundary_swap
          (states (i + 1 + distance)) (states (i + 1 + distance + 1))
          (input (i + 1 + distance)) (output (i + 1 + distance))
          (steps (i + 1 + distance) (by omega))
          (evenOther (i + 1 + distance) (by omega) (by omega))
        have index : i + 1 + (distance + 1) = i + 1 + distance + 1 := by omega
        rw [index]
        intro nextAligned
        apply ih (by omega)
        exact swap.2.symm.trans (nextAligned.symm.trans swap.1)
  have terminalIndex : i + 1 + (n - (i + 1)) = n := by omega
  have finalDefect := tail (n - (i + 1)) (by omega)
  rw [terminalIndex] at finalDefect
  exact Or.inr ⟨birth.1, atSelected, birth.2.1, birth.2.2.1, finalDefect⟩

/-- The extra predecessor cell is the actual flat map already supplied
by ab5. The nine downstream cells are kept separately on the SAME words. -/
theorem actual_flat_incoming_cell
    (t J : Nat) (z w : Nat → Nat)
    (incoming : ActualWFlatIncomingAt t J z w)
    (i : Nat) (inside : i < J / 2) :
    OriginalCell
      (actualState J (columnSum z J) i) (columnSum z J i)
      (actualState J (columnSum z J) (i + 1)) (columnSum w J i) := by
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have room : i < J := by omega
  have reflectedIndex : J - (i + 1) = J - 1 - i := by omega
  have symmetric := columnSum_symmetric z J i room
  refine ⟨actual_transition J (columnSum z J) admissible i inside, ?_⟩
  calc
    emit (actualState J (columnSum z J) i) (columnSum z J i)
        (actualState J (columnSum z J) (i + 1)).high =
        output (columnSum z J) i +
          output (columnSum z J) (J - 1 - i) := by
      simp only [emit, actualState, incoming.ending, if_true, output,
        reflectedIndex, ← symmetric]
    _ = nextColumns (columnSum z J) J i := by
      simp only [nextColumns, incoming.ending, if_true, columnSum, reflected]
    _ = columnSum w J i := incoming.same_digits.columns i room

theorem actual_flat_boundary_steps
    (t J : Nat) (z w : Nat → Nat)
    (incoming : ActualWFlatIncomingAt t J z w) :
    ∀ i, i < J / 2 →
      FlatBoundaryStep
        (actualState J (columnSum z J) i) (columnSum z J i)
        (actualState J (columnSum z J) (i + 1)) (columnSum w J i) := by
  intro i inside
  have bounded := columnSum_bounded z J incoming.canonical.2.1
  have lowBit := carry_bounded (columnSum z J) J bounded i (by omega)
  exact original_flat_boundary_step
    (actualState J (columnSum z J) i)
    (actualState J (columnSum z J) (i + 1))
    (columnSum z J i) (columnSum w J i)
    (actual_flat_incoming_cell t J z w incoming i inside)
    incoming.ending lowBit

/-- Both actual center digits and their paired coefficients are explicit.
The center is at the SAME J/2 in both z and w; their widths are equal. -/
structure OddWCenterDefectAt (J : Nat) (z w : Nat → Nat) : Prop where
  width : J = 2 * (J / 2) + 1
  source_center : columnSum z J (J / 2) = 2 * z (J / 2)
  target_center : columnSum w J (J / 2) = 2 * w (J / 2)
  terminal : TerminalLink (actualState J (columnSum z J) (J / 2))
    (some (columnSum z J (J / 2))) none (some (columnSum w J (J / 2)))
  center_equation :
    w (J / 2) + 10 * carry (columnSum z J) (J - J / 2) =
      columnSum z J (J / 2) + carry (columnSum z J) (J / 2)
  complementary :
    carry (columnSum z J) (J / 2) +
      carry (columnSum z J) (J - J / 2) = 1
  modes :
    (carry (columnSum z J) (J / 2) = 0 ∧
      carry (columnSum z J) (J - J / 2) = 1 ∧
      10 ≤ columnSum z J (J / 2) ∧
      columnSum z J (J / 2) ≤ 18 ∧
      w (J / 2) + 10 = columnSum z J (J / 2) ∧
      columnSum w J (J / 2) % 4 = 0) ∨
    (carry (columnSum z J) (J / 2) = 1 ∧
      carry (columnSum z J) (J - J / 2) = 0 ∧
      columnSum z J (J / 2) ≤ 8 ∧
      w (J / 2) = columnSum z J (J / 2) + 1 ∧
      columnSum w J (J / 2) % 4 = 2)

/-- An unequal center boundary is impossible in even width. In odd width
the genuine source center equation gives exactly the two retained modes. -/
theorem actual_flat_terminal_defect
    (t J : Nat) (z w : Nat → Nat)
    (incoming : ActualWFlatIncomingAt t J z w)
    (defect : (actualState J (columnSum z J) (J / 2)).low ≠
      (actualState J (columnSum z J) (J / 2)).high) :
    OddWCenterDefectAt J z w := by
  have different : carry (columnSum z J) (J / 2) ≠
      carry (columnSum z J) (J - J / 2) := defect
  have notEven : J ≠ 2 * (J / 2) := by
    intro evenWidth
    have middle : J - J / 2 = J / 2 := by omega
    exact different (by rw [middle])
  have oddWidth : J = 2 * (J / 2) + 1 := by
    have division := Nat.mod_add_div J 2
    have remainder := Nat.mod_lt J (by decide : 0 < 2)
    omega
  have inside : J / 2 < J := by omega
  have centerIndex : J - 1 - J / 2 = J / 2 := by omega
  have sourceCenter : columnSum z J (J / 2) = 2 * z (J / 2) := by
    simp only [columnSum, reflected, centerIndex]
    omega
  have targetCenter : columnSum w J (J / 2) = 2 * w (J / 2) := by
    simp only [columnSum, reflected, centerIndex]
    omega
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have terminal := terminal_odd_flat J (columnSum z J) (J / 2)
    oddWidth admissible incoming.ending
  rw [incoming.same_digits.columns (J / 2) inside] at terminal
  have cut : J / 2 + 1 = J - J / 2 := by omega
  have centerEquation := column_equation (columnSum z J) (J / 2)
  rw [incoming.digits (J / 2) inside, cut] at centerEquation
  have cb := carry_bounded (columnSum z J) J admissible.2.2.1
  have lowBit := cb (J / 2) (by omega)
  have highBit := cb (J - J / 2) (by omega)
  have complementary :
      carry (columnSum z J) (J / 2) +
        carry (columnSum z J) (J - J / 2) = 1 := by omega
  have sourceBound := admissible.2.2.1 (J / 2) inside
  have targetDigit : w (J / 2) ≤ 9 := by
    rw [← incoming.digits (J / 2) inside]
    exact output_bounded (columnSum z J) (J / 2)
  refine ⟨oddWidth, sourceCenter, targetCenter, terminal,
    centerEquation, complementary, ?_⟩
  by_cases lowZero : carry (columnSum z J) (J / 2) = 0
  · exact Or.inl ⟨lowZero, by omega, by omega, sourceBound,
      by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The extra actual cell and the original flagged nine-cell share W
coefficient and index at every interior position. The final disjunction
keeps the original selected i, including when a second odd j is supplied. -/
def CoupledWBoundaryAt
    (L W U K J : Nat) (d e g h p u v w z : Nat → Nat) (i : Nat) : Prop :=
  (∀ a, a < J / 2 →
    FlatBoundaryStep
      (actualState J (columnSum z J) a) (columnSum z J a)
      (actualState J (columnSum z J) (a + 1)) (columnSum w J a) ∧
    FlaggedNineCell
      (controlAt J (witnessWords L W U K J d e g h p u v w) a)
      (flagsAt (witnessWords L W U K J d e g h p u v w) a)
      (labelsAt (witnessWords L W U K J d e g h p u v w) a)
      (controlAt J (witnessWords L W U K J d e g h p u v w) (a + 1))
      (flagsAt (witnessWords L W U K J d e g h p u v w) (a + 1))) ∧
  ((∃ j : Nat, j < J / 2 ∧ j ≠ i ∧ columnSum w J j % 2 = 1) ∨
   (columnSum z J i ≠ 9 ∧
    carry (columnSum z J) i = carry (columnSum z J) (J - i) ∧
    carry (columnSum z J) (i + 1) = carry (columnSum z J) i ∧
    carry (columnSum z J) i + carry (columnSum z J) (J - 1 - i) = 1 ∧
    OddWCenterDefectAt J z w))

/-- The old prefix is first, so both original nine-map center alternatives
remain. The supplied odd index and predecessor are consumed literally;
there is no new first-witness selection or additional evenness premise. -/
theorem actual_selected_w_defect_restriction
    (t L W U K J : Nat) (d e g h p u v w z : Nat → Nat)
    (parity : CenterParity) (bits : CutInputs)
    (given : ActualWPrefixAt t L W U K J d e g h p u v w parity bits)
    (incoming : ActualWFlatIncomingAt t J z w)
    (i : Nat) (inside : i < J / 2) (odd : columnSum w J i % 2 = 1) :
    ActualWPrefixAt t L W U K J d e g h p u v w parity bits ∧
    ActualWFlatIncomingAt t J z w ∧
    CoupledWBoundaryAt L W U K J d e g h p u v w z i := by
  have steps := actual_flat_boundary_steps t J z w incoming
  have admissible : Admissible J (columnSum z J) :=
    NormalizationBridge.canonical_admissible _ _ _ incoming.canonical
  have initialActual := actual_initial J (columnSum z J) admissible
  rw [incoming.ending] at initialActual
  have origin :
      (actualState J (columnSum z J) 0).low =
        (actualState J (columnSum z J) 0).high := by
    rw [initialActual]
    rfl
  have outcome := flat_path_other_odd_or_defect (J / 2) i
    (actualState J (columnSum z J)) (columnSum z J) (columnSum w J)
    origin steps inside odd
  refine ⟨given, incoming, ?_, ?_⟩
  · intro a room
    exact ⟨steps a room, given.original.path.interior a room⟩
  · rcases outcome with another | finalDefect
    · exact Or.inl another
    · have center := actual_flat_terminal_defect t J z w incoming
        finalDefect.2.2.2.2
      have reflectedIndex : J - (i + 1) = J - 1 - i := by omega
      refine Or.inr ⟨finalDefect.1, finalDefect.2.1,
        finalDefect.2.2.1, ?_, center⟩
      simpa only [actualState, reflectedIndex] using finalDefect.2.2.2.1

/-- Exact original27 caller and SAME selected odd i. All old history,
modular conditions, incoming map, port inequality and prefix guard remain
first; the complete coupled boundary law is appended at that witness. -/
theorem actual_original16_w_boundary_defect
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
    (endOne : carry (columnSum p K) K = 1):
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
              CoupledWBoundaryAt L W U K J d e g h p u v w z i) := by
  obtain ⟨same, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, joint, branches⟩ :=
      actual_original16_w_odd_suffix t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  refine ⟨same, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint, ?_⟩
  intro parity alias
  obtain ⟨bits, suppliedPrefix, conditions, z, i,
    incoming, inside, odd, portsDiffer, suffixGuard⟩ := branches parity alias
  have propagation := actual_selected_w_defect_restriction t L W U K J
    d e g h p u v w z parity bits suppliedPrefix incoming i inside odd
  exact ⟨bits, suppliedPrefix, conditions, z, i, incoming,
    inside, odd, portsDiffer, suffixGuard, propagation.2.2⟩

end Direct196Nongrowth.KFourCompletedWBoundaryDefect
