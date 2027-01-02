import P196.Direct196Nongrowth.KFourNineMapResidualRelation

/-!
SOURCE_ONLY_UNCOMPILED.
The required first interior cell excludes epsilon=1 at the SAME cut3.
No enumeration or global terminal exclusion is asserted.
The two private scalar lemmas are literal copies from baa290bd;
its private declarations are not public imports.
-/
namespace Direct196Nongrowth.KFourNineMapInitialModeRestriction

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation

set_option autoImplicit false
set_option Elab.async false

private theorem flat_zero_one_output_le_seventeen
    (s next : State) (q output : Nat)
    (flat : s.overflow = 0) (low : s.low = 0) (high : s.high = 1)
    (cell : OriginalCell s q next output) : output ≤ 17 := by
  rcases cell with ⟨⟨label, _started, bit, reflected, _next⟩, emitted⟩
  rw [high] at reflected
  by_cases small : q < 10
  · have qNine : q = 9 := by omega
    have bitOne : next.high = 1 := by omega
    simp [emit, flat, low, qNine, bitOne] at emitted
    omega
  · have firstMod : q % 10 = q - 10 := by omega
    have secondMod : (q + next.high) % 10 = q + next.high - 10 := by omega
    have outputEquation : q % 10 + (q + next.high) % 10 = output := by
      simpa [emit, flat, low] using emitted
    rw [firstMod, secondMod] at outputEquation
    omega

private theorem growing_one_zero_delay_output_le_eight
    (s next : State) (q output : Nat)
    (growing : s.overflow = 1) (low : s.low = 1)
    (high : s.high = 1) (delay : s.delay = 0)
    (upper : q ≤ 17) (cell : OriginalCell s q next output) : output ≤ 8 := by
  rcases cell with ⟨⟨_label, _started, bit, reflected, _next⟩, emitted⟩
  rw [high] at reflected
  have lower : 9 ≤ q := by omega
  have residue : (q + 1) % 10 = q - 9 := by omega
  have outputEquation : (q + 1) % 10 = output := by
    simpa [emit, growing, low, delay] using emitted
  rw [residue] at outputEquation
  omega

theorem first_cell_initial_modes
    (bits : CutInputs) (compatible : CutCompatible bits)
    (target : NineControl) (x : NineLabels)
    (cell : NineCell (cutControl bits) x target) :
    bits.epsilon.val = 0 ∧ bits.eta.val = 1 ∧ x.e ≤ 8 := by
  have gUpper := flat_zero_one_output_le_seventeen
    (cutControl bits).h target.h x.h x.g rfl rfl rfl cell.h
  have eUpper := growing_one_zero_delay_output_le_eight
    (cutControl bits).g target.g x.g x.e rfl rfl rfl rfl gUpper cell.g
  have reflected := cell.e.1.2.2.2.1
  change (x.e + target.e.high) / 10 = bits.epsilon.val at reflected
  have bit := cell.e.1.2.2.1
  have epsilonZero : bits.epsilon.val = 0 := by omega
  have etaOne : bits.eta.val = 1 := by
    unfold CutCompatible at compatible
    rcases compatible with zeroPair | oneZero | oneOne
    · exact zeroPair.2
    · omega
    · omega
  exact ⟨epsilonZero, etaOne, eUpper⟩

theorem first_cell_e_bounds
    (bits : CutInputs) (compatible : CutCompatible bits)
    (target : NineControl) (x : NineLabels)
    (cell : NineCell (cutControl bits) x target) :
    4 ≤ x.e ∧ x.e ≤ 8 ∧ target.e.low = 0 := by
  obtain ⟨_epsilonZero, etaOne, eUpper⟩ :=
    first_cell_initial_modes bits compatible target x cell
  have aReflected := cell.a.1.2.2.2.1
  change (x.a + target.a.high) / 10 = bits.eta.val at aReflected
  rw [etaOne] at aReflected
  have aBit := cell.a.1.2.2.1
  have eBit := cell.e.1.2.2.1
  have eOutput := cell.e.2
  change x.e % 10 + (x.e + target.e.high) % 10 = x.a at eOutput
  have eStep := congrArg State.low cell.e.1.2.2.2.2
  change target.e.low = x.e / 10 at eStep
  constructor
  · omega
  exact ⟨eUpper, by omega⟩

theorem first_cell_e_flag_false
    (bits : CutInputs) (compatible : CutCompatible bits)
    (target : NineControl) (x : NineLabels) (after : HighFlags)
    (cell : FlaggedNineCell (cutControl bits) ⟨false, false, true⟩ x target after) :
    after.e = false := by
  have upper := (first_cell_initial_modes bits compatible target x cell.1).2.2
  rw [cell.2]
  simp [tickFlags, show ¬ 10 ≤ x.e by omega]

theorem residual_initial_refinement
    (n : Nat) (parity : CenterParity)
    (states : Nat → NineControl) (labels : Nat → NineLabels)
    (flags : Nat → HighFlags)
    (trace : ResidualTrace n parity states labels flags) :
    ResidualTrace n parity states labels flags ∧
      ∃ bits : CutInputs, CutCompatible bits ∧ states 3 = cutControl bits ∧
        bits.epsilon.val = 0 ∧ bits.eta.val = 1 ∧
        4 ≤ (labels 3).e ∧ (labels 3).e ≤ 8 ∧
        (states 4).e.low = 0 ∧ (flags 4).e = false := by
  have inherited := trace
  obtain ⟨bits, compatible, start⟩ := trace.start
  have step := trace.steps 3 (by omega) trace.room
  rw [start, trace.initial_flags] at step
  have modes := first_cell_initial_modes bits compatible (states 4) (labels 3) step.1
  have bounds := first_cell_e_bounds bits compatible (states 4) (labels 3) step.1
  have flag := first_cell_e_flag_false bits compatible (states 4) (labels 3) (flags 4) step
  exact ⟨inherited, bits, compatible, start, modes.1, modes.2.1,
    bounds.1, bounds.2.1, bounds.2.2, flag⟩

def InitialCutRefinementAt
    (L W U K J : Nat) (d e g h p u v w : Nat → Nat) : Prop :=
  ∃ bits : CutInputs, CutCompatible bits ∧
    controlAt J (witnessWords L W U K J d e g h p u v w) 3 = cutControl bits ∧
    columnSum w J 1 = 7 + 9 * bits.sigma.val ∧
    columnSum w J 2 = 2 + 9 * bits.tau.val ∧
    bits.epsilon.val = 0 ∧ bits.eta.val = 1 ∧
    4 ≤ columnSum e L 3 ∧ columnSum e L 3 ≤ 8 ∧
    (flagsAt (witnessWords L W U K J d e g h p u v w) 4).e = false

theorem same_actual_initial_refinement
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      NinePrefixToCenterAt L W U K J d e g h p u v w ∧
      InitialCutRefinementAt L W U K J d e g h p u v w := by
  obtain ⟨bits, compatible, start, second, third⟩ :=
    actual_cut_code L W U K J d e g h p u v w path.first
  have step := path.interior 3 path.first.room
  rw [start, path.initial_flags] at step
  have modes := first_cell_initial_modes bits compatible _ _ step.1
  have bounds := first_cell_e_bounds bits compatible _ _ step.1
  have flag := first_cell_e_flag_false bits compatible _ _ _ step
  exact ⟨held, path, bits, compatible, start, second, third,
    modes.1, modes.2.1, bounds.1, bounds.2.1, flag⟩

#print axioms first_cell_initial_modes
#print axioms first_cell_e_bounds
#print axioms first_cell_e_flag_false
#print axioms residual_initial_refinement
#print axioms InitialCutRefinementAt
#print axioms same_actual_initial_refinement

end Direct196Nongrowth.KFourNineMapInitialModeRestriction
