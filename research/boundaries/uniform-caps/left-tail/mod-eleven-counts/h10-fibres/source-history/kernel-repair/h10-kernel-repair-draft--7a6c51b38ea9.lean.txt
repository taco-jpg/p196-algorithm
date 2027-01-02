import P196.OriginalCountObserver.ThirdModElevenAliasExclusion

/-!
Exact causal classification of the 39 literal candidates at qqengjchA.
The parent coverage theorem is reused unchanged. Each inverse calculation
retains both original width/parity branches and all terminal conditions.
This module classifies the displayed finite list; it does not assert
that the list exhausts an observer fibre, or that the eight survivors
are safe at future times.
-/
namespace P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Target, unique parent, unique grandparent. -/
private def inverseRows : List (Word × Word × Word) :=
[
  (⟨[12, 16, 8, 17, 2, 9, 6, 3], none⟩, ⟨[6, 8, 4, 8, 11, 9, 2, 11], none⟩, ⟨[3, 4, 2, 4, 5, 9, 11, 5], none⟩),
  (⟨[16, 16, 4, 17, 2, 9, 6, 3], none⟩, ⟨[8, 8, 2, 8, 11, 9, 2, 11], none⟩, ⟨[4, 4, 1, 4, 5, 9, 11, 5], none⟩),
  (⟨[17, 0, 5, 13, 2, 9, 6, 3], none⟩, ⟨[8, 10, 2, 6, 11, 9, 2, 11], none⟩, ⟨[4, 5, 1, 3, 5, 9, 11, 5], none⟩),
  (⟨[12, 16, 4, 17, 6, 9, 6, 3], none⟩, ⟨[6, 8, 2, 8, 13, 9, 2, 11], none⟩, ⟨[3, 4, 1, 4, 6, 9, 11, 5], none⟩),
  (⟨[16, 16, 0, 17, 6, 9, 6, 3], none⟩, ⟨[8, 8, 0, 8, 13, 9, 2, 11], none⟩, ⟨[4, 4, 0, 4, 6, 9, 11, 5], none⟩),
  (⟨[12, 12, 5, 1, 7, 9, 6, 3], none⟩, ⟨[6, 6, 2, 10, 13, 9, 2, 11], none⟩, ⟨[3, 3, 1, 5, 6, 9, 11, 5], none⟩),
  (⟨[14, 7, 13, 4, 9, 9, 14, 3], none⟩, ⟨[7, 3, 16, 11, 14, 9, 6, 11], none⟩, ⟨[3, 11, 17, 15, 6, 9, 13, 5], none⟩),
  (⟨[14, 11, 13, 0, 9, 9, 14, 3], none⟩, ⟨[7, 5, 16, 9, 14, 9, 6, 11], none⟩, ⟨[3, 12, 17, 14, 6, 9, 13, 5], none⟩),
  (⟨[18, 15, 4, 16, 12, 9, 14, 3], none⟩, ⟨[9, 7, 12, 7, 16, 9, 6, 11], none⟩, ⟨[4, 13, 15, 13, 7, 9, 13, 5], none⟩),
  (⟨[10, 3, 13, 8, 13, 9, 14, 3], none⟩, ⟨[5, 1, 16, 13, 16, 9, 6, 11], none⟩, ⟨[2, 10, 17, 16, 7, 9, 13, 5], none⟩),
  (⟨[10, 7, 13, 4, 13, 9, 14, 3], none⟩, ⟨[5, 3, 16, 11, 16, 9, 6, 11], none⟩, ⟨[2, 11, 17, 15, 7, 9, 13, 5], none⟩),
  (⟨[18, 3, 5, 8, 13, 9, 14, 3], none⟩, ⟨[9, 1, 12, 13, 16, 9, 6, 11], none⟩, ⟨[4, 10, 15, 16, 7, 9, 13, 5], none⟩),
  (⟨[18, 7, 5, 4, 13, 9, 14, 3], none⟩, ⟨[9, 3, 12, 11, 16, 9, 6, 11], none⟩, ⟨[4, 11, 15, 15, 7, 9, 13, 5], none⟩),
  (⟨[18, 11, 5, 0, 13, 9, 14, 3], none⟩, ⟨[9, 5, 12, 9, 16, 9, 6, 11], none⟩, ⟨[4, 12, 15, 14, 7, 9, 13, 5], none⟩),
  (⟨[18, 15, 0, 16, 16, 9, 14, 3], none⟩, ⟨[9, 7, 10, 7, 18, 9, 6, 11], none⟩, ⟨[4, 13, 14, 13, 8, 9, 13, 5], none⟩),
  (⟨[14, 3, 5, 8, 17, 9, 14, 3], none⟩, ⟨[7, 1, 12, 13, 18, 9, 6, 11], none⟩, ⟨[3, 10, 15, 16, 8, 9, 13, 5], none⟩),
  (⟨[14, 7, 5, 4, 17, 9, 14, 3], none⟩, ⟨[7, 3, 12, 11, 18, 9, 6, 11], none⟩, ⟨[3, 11, 15, 15, 8, 9, 13, 5], none⟩),
  (⟨[18, 3, 1, 8, 17, 9, 14, 3], none⟩, ⟨[9, 1, 10, 13, 18, 9, 6, 11], none⟩, ⟨[4, 10, 14, 16, 8, 9, 13, 5], none⟩),
  (⟨[18, 7, 1, 4, 17, 9, 14, 3], none⟩, ⟨[9, 3, 10, 11, 18, 9, 6, 11], none⟩, ⟨[4, 11, 14, 15, 8, 9, 13, 5], none⟩),
  (⟨[18, 11, 1, 0, 17, 9, 14, 3], none⟩, ⟨[9, 5, 10, 9, 18, 9, 6, 11], none⟩, ⟨[4, 12, 14, 14, 8, 9, 13, 5], none⟩),
  (⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩, ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩, ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩),
  (⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩, ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩, ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩),
  (⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩, ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩, ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩),
  (⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩, ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩, ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩),
  (⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩, ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩, ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩),
  (⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩, ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩, ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩),
  (⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩, ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩, ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩),
  (⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩, ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩, ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩),
  (⟨[14, 11, 12, 16, 12, 9, 10, 7], none⟩, ⟨[7, 5, 16, 7, 16, 9, 4, 13], none⟩, ⟨[3, 12, 17, 13, 7, 9, 12, 6], none⟩),
  (⟨[18, 11, 8, 16, 12, 9, 10, 7], none⟩, ⟨[9, 5, 14, 7, 16, 9, 4, 13], none⟩, ⟨[4, 12, 16, 13, 7, 9, 12, 6], none⟩),
  (⟨[18, 15, 8, 12, 12, 9, 10, 7], none⟩, ⟨[9, 7, 14, 5, 16, 9, 4, 13], none⟩, ⟨[4, 13, 16, 12, 7, 9, 12, 6], none⟩),
  (⟨[14, 7, 13, 0, 13, 9, 10, 7], none⟩, ⟨[7, 3, 16, 9, 16, 9, 4, 13], none⟩, ⟨[3, 11, 17, 14, 7, 9, 12, 6], none⟩),
  (⟨[14, 11, 8, 16, 16, 9, 10, 7], none⟩, ⟨[7, 5, 14, 7, 18, 9, 4, 13], none⟩, ⟨[3, 12, 16, 13, 8, 9, 12, 6], none⟩),
  (⟨[18, 11, 4, 16, 16, 9, 10, 7], none⟩, ⟨[9, 5, 12, 7, 18, 9, 4, 13], none⟩, ⟨[4, 12, 15, 13, 8, 9, 12, 6], none⟩),
  (⟨[18, 15, 4, 12, 16, 9, 10, 7], none⟩, ⟨[9, 7, 12, 5, 18, 9, 4, 13], none⟩, ⟨[4, 13, 15, 12, 8, 9, 12, 6], none⟩),
  (⟨[10, 3, 13, 4, 17, 9, 10, 7], none⟩, ⟨[5, 1, 16, 11, 18, 9, 4, 13], none⟩, ⟨[2, 10, 17, 15, 8, 9, 12, 6], none⟩),
  (⟨[10, 7, 13, 0, 17, 9, 10, 7], none⟩, ⟨[5, 3, 16, 9, 18, 9, 4, 13], none⟩, ⟨[2, 11, 17, 14, 8, 9, 12, 6], none⟩),
  (⟨[18, 3, 5, 4, 17, 9, 10, 7], none⟩, ⟨[9, 1, 12, 11, 18, 9, 4, 13], none⟩, ⟨[4, 10, 15, 15, 8, 9, 12, 6], none⟩),
  (⟨[18, 7, 5, 0, 17, 9, 10, 7], none⟩, ⟨[9, 3, 12, 9, 18, 9, 4, 13], none⟩, ⟨[4, 11, 15, 14, 8, 9, 12, 6], none⟩)
]

def fibre39 : List Word := inverseRows.map (fun r => r.1)

def survivors8 : List Word :=
  [⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩,
   ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩,
   ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩,
   ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩,
   ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩,
   ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩,
   ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩,
   ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩]

theorem fibre_lengths : fibre39.length = 39 ∧ survivors8.length = 8 := by
  decide

/- Each finite inverse row is checked separately. The aggregate uses
proved constants instead of reducing the complete row bank at once. -/
private theorem h3_inverse_row_00 :
    predecessors ⟨[12, 16, 8, 17, 2, 9, 6, 3], none⟩ = [⟨[6, 8, 4, 8, 11, 9, 2, 11], none⟩] ∧
    predecessors ⟨[6, 8, 4, 8, 11, 9, 2, 11], none⟩ = [⟨[3, 4, 2, 4, 5, 9, 11, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_01 :
    predecessors ⟨[16, 16, 4, 17, 2, 9, 6, 3], none⟩ = [⟨[8, 8, 2, 8, 11, 9, 2, 11], none⟩] ∧
    predecessors ⟨[8, 8, 2, 8, 11, 9, 2, 11], none⟩ = [⟨[4, 4, 1, 4, 5, 9, 11, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_02 :
    predecessors ⟨[17, 0, 5, 13, 2, 9, 6, 3], none⟩ = [⟨[8, 10, 2, 6, 11, 9, 2, 11], none⟩] ∧
    predecessors ⟨[8, 10, 2, 6, 11, 9, 2, 11], none⟩ = [⟨[4, 5, 1, 3, 5, 9, 11, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_03 :
    predecessors ⟨[12, 16, 4, 17, 6, 9, 6, 3], none⟩ = [⟨[6, 8, 2, 8, 13, 9, 2, 11], none⟩] ∧
    predecessors ⟨[6, 8, 2, 8, 13, 9, 2, 11], none⟩ = [⟨[3, 4, 1, 4, 6, 9, 11, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_04 :
    predecessors ⟨[16, 16, 0, 17, 6, 9, 6, 3], none⟩ = [⟨[8, 8, 0, 8, 13, 9, 2, 11], none⟩] ∧
    predecessors ⟨[8, 8, 0, 8, 13, 9, 2, 11], none⟩ = [⟨[4, 4, 0, 4, 6, 9, 11, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_05 :
    predecessors ⟨[12, 12, 5, 1, 7, 9, 6, 3], none⟩ = [⟨[6, 6, 2, 10, 13, 9, 2, 11], none⟩] ∧
    predecessors ⟨[6, 6, 2, 10, 13, 9, 2, 11], none⟩ = [⟨[3, 3, 1, 5, 6, 9, 11, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_06 :
    predecessors ⟨[14, 7, 13, 4, 9, 9, 14, 3], none⟩ = [⟨[7, 3, 16, 11, 14, 9, 6, 11], none⟩] ∧
    predecessors ⟨[7, 3, 16, 11, 14, 9, 6, 11], none⟩ = [⟨[3, 11, 17, 15, 6, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_07 :
    predecessors ⟨[14, 11, 13, 0, 9, 9, 14, 3], none⟩ = [⟨[7, 5, 16, 9, 14, 9, 6, 11], none⟩] ∧
    predecessors ⟨[7, 5, 16, 9, 14, 9, 6, 11], none⟩ = [⟨[3, 12, 17, 14, 6, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_08 :
    predecessors ⟨[18, 15, 4, 16, 12, 9, 14, 3], none⟩ = [⟨[9, 7, 12, 7, 16, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 7, 12, 7, 16, 9, 6, 11], none⟩ = [⟨[4, 13, 15, 13, 7, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_09 :
    predecessors ⟨[10, 3, 13, 8, 13, 9, 14, 3], none⟩ = [⟨[5, 1, 16, 13, 16, 9, 6, 11], none⟩] ∧
    predecessors ⟨[5, 1, 16, 13, 16, 9, 6, 11], none⟩ = [⟨[2, 10, 17, 16, 7, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_10 :
    predecessors ⟨[10, 7, 13, 4, 13, 9, 14, 3], none⟩ = [⟨[5, 3, 16, 11, 16, 9, 6, 11], none⟩] ∧
    predecessors ⟨[5, 3, 16, 11, 16, 9, 6, 11], none⟩ = [⟨[2, 11, 17, 15, 7, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_11 :
    predecessors ⟨[18, 3, 5, 8, 13, 9, 14, 3], none⟩ = [⟨[9, 1, 12, 13, 16, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 1, 12, 13, 16, 9, 6, 11], none⟩ = [⟨[4, 10, 15, 16, 7, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_12 :
    predecessors ⟨[18, 7, 5, 4, 13, 9, 14, 3], none⟩ = [⟨[9, 3, 12, 11, 16, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 3, 12, 11, 16, 9, 6, 11], none⟩ = [⟨[4, 11, 15, 15, 7, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_13 :
    predecessors ⟨[18, 11, 5, 0, 13, 9, 14, 3], none⟩ = [⟨[9, 5, 12, 9, 16, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 5, 12, 9, 16, 9, 6, 11], none⟩ = [⟨[4, 12, 15, 14, 7, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_14 :
    predecessors ⟨[18, 15, 0, 16, 16, 9, 14, 3], none⟩ = [⟨[9, 7, 10, 7, 18, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 7, 10, 7, 18, 9, 6, 11], none⟩ = [⟨[4, 13, 14, 13, 8, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_15 :
    predecessors ⟨[14, 3, 5, 8, 17, 9, 14, 3], none⟩ = [⟨[7, 1, 12, 13, 18, 9, 6, 11], none⟩] ∧
    predecessors ⟨[7, 1, 12, 13, 18, 9, 6, 11], none⟩ = [⟨[3, 10, 15, 16, 8, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_16 :
    predecessors ⟨[14, 7, 5, 4, 17, 9, 14, 3], none⟩ = [⟨[7, 3, 12, 11, 18, 9, 6, 11], none⟩] ∧
    predecessors ⟨[7, 3, 12, 11, 18, 9, 6, 11], none⟩ = [⟨[3, 11, 15, 15, 8, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_17 :
    predecessors ⟨[18, 3, 1, 8, 17, 9, 14, 3], none⟩ = [⟨[9, 1, 10, 13, 18, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 1, 10, 13, 18, 9, 6, 11], none⟩ = [⟨[4, 10, 14, 16, 8, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_18 :
    predecessors ⟨[18, 7, 1, 4, 17, 9, 14, 3], none⟩ = [⟨[9, 3, 10, 11, 18, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 3, 10, 11, 18, 9, 6, 11], none⟩ = [⟨[4, 11, 14, 15, 8, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_19 :
    predecessors ⟨[18, 11, 1, 0, 17, 9, 14, 3], none⟩ = [⟨[9, 5, 10, 9, 18, 9, 6, 11], none⟩] ∧
    predecessors ⟨[9, 5, 10, 9, 18, 9, 6, 11], none⟩ = [⟨[4, 12, 14, 14, 8, 9, 13, 5], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_20 :
    predecessors ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩ = [⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩] ∧
    predecessors ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩ = [⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_21 :
    predecessors ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩ = [⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩] ∧
    predecessors ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩ = [⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_22 :
    predecessors ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩ = [⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩] ∧
    predecessors ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩ = [⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_23 :
    predecessors ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩ = [⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩] ∧
    predecessors ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩ = [⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_24 :
    predecessors ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩ = [⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩] ∧
    predecessors ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩ = [⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_25 :
    predecessors ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩ = [⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩] ∧
    predecessors ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩ = [⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_26 :
    predecessors ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ = [⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩] ∧
    predecessors ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩ = [⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_27 :
    predecessors ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩ = [⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩] ∧
    predecessors ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩ = [⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_28 :
    predecessors ⟨[14, 11, 12, 16, 12, 9, 10, 7], none⟩ = [⟨[7, 5, 16, 7, 16, 9, 4, 13], none⟩] ∧
    predecessors ⟨[7, 5, 16, 7, 16, 9, 4, 13], none⟩ = [⟨[3, 12, 17, 13, 7, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_29 :
    predecessors ⟨[18, 11, 8, 16, 12, 9, 10, 7], none⟩ = [⟨[9, 5, 14, 7, 16, 9, 4, 13], none⟩] ∧
    predecessors ⟨[9, 5, 14, 7, 16, 9, 4, 13], none⟩ = [⟨[4, 12, 16, 13, 7, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_30 :
    predecessors ⟨[18, 15, 8, 12, 12, 9, 10, 7], none⟩ = [⟨[9, 7, 14, 5, 16, 9, 4, 13], none⟩] ∧
    predecessors ⟨[9, 7, 14, 5, 16, 9, 4, 13], none⟩ = [⟨[4, 13, 16, 12, 7, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_31 :
    predecessors ⟨[14, 7, 13, 0, 13, 9, 10, 7], none⟩ = [⟨[7, 3, 16, 9, 16, 9, 4, 13], none⟩] ∧
    predecessors ⟨[7, 3, 16, 9, 16, 9, 4, 13], none⟩ = [⟨[3, 11, 17, 14, 7, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_32 :
    predecessors ⟨[14, 11, 8, 16, 16, 9, 10, 7], none⟩ = [⟨[7, 5, 14, 7, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[7, 5, 14, 7, 18, 9, 4, 13], none⟩ = [⟨[3, 12, 16, 13, 8, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_33 :
    predecessors ⟨[18, 11, 4, 16, 16, 9, 10, 7], none⟩ = [⟨[9, 5, 12, 7, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[9, 5, 12, 7, 18, 9, 4, 13], none⟩ = [⟨[4, 12, 15, 13, 8, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_34 :
    predecessors ⟨[18, 15, 4, 12, 16, 9, 10, 7], none⟩ = [⟨[9, 7, 12, 5, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[9, 7, 12, 5, 18, 9, 4, 13], none⟩ = [⟨[4, 13, 15, 12, 8, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_35 :
    predecessors ⟨[10, 3, 13, 4, 17, 9, 10, 7], none⟩ = [⟨[5, 1, 16, 11, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[5, 1, 16, 11, 18, 9, 4, 13], none⟩ = [⟨[2, 10, 17, 15, 8, 9, 12, 6], none⟩] := by
  exact ⟨alias_predecessor_list, alias_parent_predecessor_list⟩

private theorem h3_inverse_row_36 :
    predecessors ⟨[10, 7, 13, 0, 17, 9, 10, 7], none⟩ = [⟨[5, 3, 16, 9, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[5, 3, 16, 9, 18, 9, 4, 13], none⟩ = [⟨[2, 11, 17, 14, 8, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_37 :
    predecessors ⟨[18, 3, 5, 4, 17, 9, 10, 7], none⟩ = [⟨[9, 1, 12, 11, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[9, 1, 12, 11, 18, 9, 4, 13], none⟩ = [⟨[4, 10, 15, 15, 8, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_inverse_row_38 :
    predecessors ⟨[18, 7, 5, 0, 17, 9, 10, 7], none⟩ = [⟨[9, 3, 12, 9, 18, 9, 4, 13], none⟩] ∧
    predecessors ⟨[9, 3, 12, 9, 18, 9, 4, 13], none⟩ = [⟨[4, 11, 15, 14, 8, 9, 12, 6], none⟩] := by
  decide +kernel

private theorem h3_grandparent_row_00 :
    (if (⟨[12, 16, 8, 17, 2, 9, 6, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 4, 2, 4, 5, 9, 11, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_01 :
    (if (⟨[16, 16, 4, 17, 2, 9, 6, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 4, 1, 4, 5, 9, 11, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_02 :
    (if (⟨[17, 0, 5, 13, 2, 9, 6, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 5, 1, 3, 5, 9, 11, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_03 :
    (if (⟨[12, 16, 4, 17, 6, 9, 6, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 4, 1, 4, 6, 9, 11, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_04 :
    (if (⟨[16, 16, 0, 17, 6, 9, 6, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 4, 0, 4, 6, 9, 11, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_05 :
    (if (⟨[12, 12, 5, 1, 7, 9, 6, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 3, 1, 5, 6, 9, 11, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_06 :
    (if (⟨[14, 7, 13, 4, 9, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 11, 17, 15, 6, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_07 :
    (if (⟨[14, 11, 13, 0, 9, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 12, 17, 14, 6, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_08 :
    (if (⟨[18, 15, 4, 16, 12, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 13, 15, 13, 7, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_09 :
    (if (⟨[10, 3, 13, 8, 13, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[2, 10, 17, 16, 7, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_10 :
    (if (⟨[10, 7, 13, 4, 13, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[2, 11, 17, 15, 7, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_11 :
    (if (⟨[18, 3, 5, 8, 13, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 10, 15, 16, 7, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_12 :
    (if (⟨[18, 7, 5, 4, 13, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 11, 15, 15, 7, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_13 :
    (if (⟨[18, 11, 5, 0, 13, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 12, 15, 14, 7, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_14 :
    (if (⟨[18, 15, 0, 16, 16, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 13, 14, 13, 8, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_15 :
    (if (⟨[14, 3, 5, 8, 17, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 10, 15, 16, 8, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_16 :
    (if (⟨[14, 7, 5, 4, 17, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 11, 15, 15, 8, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_17 :
    (if (⟨[18, 3, 1, 8, 17, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 10, 14, 16, 8, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_18 :
    (if (⟨[18, 7, 1, 4, 17, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 11, 14, 15, 8, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_19 :
    (if (⟨[18, 11, 1, 0, 17, 9, 14, 3], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 12, 14, 14, 8, 9, 13, 5], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_20 :
    (if (⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_21 :
    (if (⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_22 :
    (if (⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_23 :
    (if (⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_24 :
    (if (⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_25 :
    (if (⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_26 :
    (if (⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_27 :
    (if (⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_28 :
    (if (⟨[14, 11, 12, 16, 12, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 12, 17, 13, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_29 :
    (if (⟨[18, 11, 8, 16, 12, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 12, 16, 13, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_30 :
    (if (⟨[18, 15, 8, 12, 12, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 13, 16, 12, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_31 :
    (if (⟨[14, 7, 13, 0, 13, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 11, 17, 14, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_32 :
    (if (⟨[14, 11, 8, 16, 16, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 12, 16, 13, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_33 :
    (if (⟨[18, 11, 4, 16, 16, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 12, 15, 13, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_34 :
    (if (⟨[18, 15, 4, 12, 16, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 13, 15, 12, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_35 :
    (if (⟨[10, 3, 13, 4, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[2, 10, 17, 15, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_36 :
    (if (⟨[10, 7, 13, 0, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[2, 11, 17, 14, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_37 :
    (if (⟨[18, 3, 5, 4, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 10, 15, 15, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem h3_grandparent_row_38 :
    (if (⟨[18, 7, 5, 0, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 11, 15, 14, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

private theorem inverse_rows_checked :
    inverseRows.all (fun r =>
      decide (predecessors r.1 = [r.2.1] ∧
        predecessors r.2.1 = [r.2.2])) = true := by
  apply List.all_eq_true.mpr
  intro r hmem
  simp only [inverseRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decide_eq_true h3_inverse_row_00
  · exact decide_eq_true h3_inverse_row_01
  · exact decide_eq_true h3_inverse_row_02
  · exact decide_eq_true h3_inverse_row_03
  · exact decide_eq_true h3_inverse_row_04
  · exact decide_eq_true h3_inverse_row_05
  · exact decide_eq_true h3_inverse_row_06
  · exact decide_eq_true h3_inverse_row_07
  · exact decide_eq_true h3_inverse_row_08
  · exact decide_eq_true h3_inverse_row_09
  · exact decide_eq_true h3_inverse_row_10
  · exact decide_eq_true h3_inverse_row_11
  · exact decide_eq_true h3_inverse_row_12
  · exact decide_eq_true h3_inverse_row_13
  · exact decide_eq_true h3_inverse_row_14
  · exact decide_eq_true h3_inverse_row_15
  · exact decide_eq_true h3_inverse_row_16
  · exact decide_eq_true h3_inverse_row_17
  · exact decide_eq_true h3_inverse_row_18
  · exact decide_eq_true h3_inverse_row_19
  · exact decide_eq_true h3_inverse_row_20
  · exact decide_eq_true h3_inverse_row_21
  · exact decide_eq_true h3_inverse_row_22
  · exact decide_eq_true h3_inverse_row_23
  · exact decide_eq_true h3_inverse_row_24
  · exact decide_eq_true h3_inverse_row_25
  · exact decide_eq_true h3_inverse_row_26
  · exact decide_eq_true h3_inverse_row_27
  · exact decide_eq_true h3_inverse_row_28
  · exact decide_eq_true h3_inverse_row_29
  · exact decide_eq_true h3_inverse_row_30
  · exact decide_eq_true h3_inverse_row_31
  · exact decide_eq_true h3_inverse_row_32
  · exact decide_eq_true h3_inverse_row_33
  · exact decide_eq_true h3_inverse_row_34
  · exact decide_eq_true h3_inverse_row_35
  · exact decide_eq_true h3_inverse_row_36
  · exact decide_eq_true h3_inverse_row_37
  · exact decide_eq_true h3_inverse_row_38

/-- The 31 rejected rows have no mod11-valid third predecessor.
The eight positive rows are proved by actual witnesses below. -/
private theorem rejected_grandparents_checked :
    inverseRows.all (fun r =>
      if r.1 ∈ survivors8 then true else
        (predecessors r.2.2).all (fun w => decide (V w % 11 ≠ 0))) = true := by
  apply List.all_eq_true.mpr
  intro r hmem
  simp only [inverseRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3_grandparent_row_00
  · exact h3_grandparent_row_01
  · exact h3_grandparent_row_02
  · exact h3_grandparent_row_03
  · exact h3_grandparent_row_04
  · exact h3_grandparent_row_05
  · exact h3_grandparent_row_06
  · exact h3_grandparent_row_07
  · exact h3_grandparent_row_08
  · exact h3_grandparent_row_09
  · exact h3_grandparent_row_10
  · exact h3_grandparent_row_11
  · exact h3_grandparent_row_12
  · exact h3_grandparent_row_13
  · exact h3_grandparent_row_14
  · exact h3_grandparent_row_15
  · exact h3_grandparent_row_16
  · exact h3_grandparent_row_17
  · exact h3_grandparent_row_18
  · exact h3_grandparent_row_19
  · exact h3_grandparent_row_20
  · exact h3_grandparent_row_21
  · exact h3_grandparent_row_22
  · exact h3_grandparent_row_23
  · exact h3_grandparent_row_24
  · exact h3_grandparent_row_25
  · exact h3_grandparent_row_26
  · exact h3_grandparent_row_27
  · exact h3_grandparent_row_28
  · exact h3_grandparent_row_29
  · exact h3_grandparent_row_30
  · exact h3_grandparent_row_31
  · exact h3_grandparent_row_32
  · exact h3_grandparent_row_33
  · exact h3_grandparent_row_34
  · exact h3_grandparent_row_35
  · exact h3_grandparent_row_36
  · exact h3_grandparent_row_37
  · exact h3_grandparent_row_38

theorem third_image_fibre_mem (w : Word) (hw : w ∈ fibre39)
    (h : ThirdModElevenImage w) : w ∈ survivors8 := by
  change w ∈ inverseRows.map (fun r => r.1) at hw
  rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
  by_cases hs : r.1 ∈ survivors8
  · exact hs
  · have hRows : predecessors r.1 = [r.2.1] ∧
        predecessors r.2.1 = [r.2.2] :=
      of_decide_eq_true (List.all_eq_true.mp inverse_rows_checked r hr)
    have hCheck := List.all_eq_true.mp rejected_grandparents_checked r hr
    change (if r.1 ∈ survivors8 then true else
      (predecessors r.2.2).all (fun u => decide (V u % 11 ≠ 0))) = true at hCheck
    rw [if_neg hs] at hCheck
    obtain ⟨w0, w1, w2, h0, hz, h1, h2, he0, he1, he2⟩ := h
    have hm2 := ready_predecessor_mem w2 r.1 h2 he2
    rw [hRows.1] at hm2
    have hw2 : w2 = r.2.1 := List.mem_singleton.mp hm2
    have hm1 := ready_predecessor_mem w1 r.2.1 h1 (he1.trans hw2)
    rw [hRows.2] at hm1
    have hw1 : w1 = r.2.2 := List.mem_singleton.mp hm1
    have hm0 := ready_predecessor_mem w0 r.2.2 h0 (he0.trans hw1)
    have hn : V w0 % 11 ≠ 0 :=
      of_decide_eq_true (List.all_eq_true.mp hCheck w0 hm0)
    exact False.elim (hn hz)

theorem survivor_has_third_history (w : Word) (hw : w ∈ survivors8) :
    ThirdModElevenImage w := by
  simp only [survivors8, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩,
      ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩, ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩,
      ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩, ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩,
      ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩, ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩,
      ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩, ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩,
      ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩, ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩,
      ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩, ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[13, 0, 1, 2, 4, 5, 5], some 10⟩,
      ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩, ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩,
      ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩, ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩, ?_⟩
    decide

theorem third_image_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ThirdModElevenImage w ↔ w ∈ survivors8 :=
  ⟨third_image_fibre_mem w hw, survivor_has_third_history w⟩

private theorem fibre_startup_disjoint :
    fibre39.all (fun w => decide (w ∉ startupEight)) = true := by
  decide

theorem history_domain_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ThirdHistoryDomain w ↔ w ∈ survivors8 := by
  constructor
  · intro h
    rcases h with hs | ht
    · have hn : w ∉ startupEight :=
        of_decide_eq_true (List.all_eq_true.mp fibre_startup_disjoint w hw)
      exact False.elim (hn hs)
    · exact third_image_fibre_mem w hw ht
  · intro h
    exact Or.inr (survivor_has_third_history w h)

/-- Conditional only on membership in the displayed finite candidate
list. All-time membership in the causal domain is inherited unchanged. -/
theorem literal196_fibre_restriction (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ fibre39) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ survivors8 :=
  (history_domain_fibre_iff _ hw).mp (history_domain_literal_all_times k)

theorem canonical_fibre_restriction
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 8 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ fibre39) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ survivors8 :=
  third_image_fibre_mem _ hw (canonical_after_eight d q L k hCan hRep hk)


/-- The existing full-value modular source condition, with its complete
original admissibility representation retained. -/
abbrev ModElevenReady (w : Word) : Prop :=
  Ready w ∧ V w % 11 = 0

theorem mod_eleven_ready_step (w : Word) (h : ModElevenReady w) :
    ModElevenReady (stepWord w) := by
  refine ⟨?_, ?_⟩
  · exact P196.OriginalArithmeticGuard.ready_foldPrefix
      (NormalizationBridge.admissible_next _ _ (ready_admissible h.1))
  · rw [P196.OriginalArithmeticGuard.value_stepWord w h.1]
    exact Nat.mod_eq_zero_of_dvd
      (AstraModular.step_preserves_dvd11 _ (Nat.dvd_of_mod_eq_zero h.2))

/-- Finite candidates are filtered by the actual Ready and stepWord
conditions. Thus completeness does not assume enumerator soundness. -/
def validPredecessors (w : Word) : List Word :=
  (predecessors w).filter (fun p =>
    decide (ModElevenReady p ∧ stepWord p = w))

theorem valid_predecessors_exact (p w : Word) :
    p ∈ validPredecessors w ↔ ModElevenReady p ∧ stepWord p = w := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr
      ⟨ready_predecessor_mem p w h.1.1 h.2, decide_eq_true h⟩

/-- Every adjacent pair in a witness is the SAME actual original step.
The source modular condition is retained at every predecessor layer. -/
def ModElevenHistory : Nat → Word → Prop
  | 0, w => ModElevenReady w
  | n + 1, w =>
      ∃ p : Word, ModElevenReady p ∧ stepWord p = w ∧
        ModElevenHistory n p

def historyCheck : Nat → Word → Bool
  | 0, w => decide (ModElevenReady w)
  | n + 1, w => (validPredecessors w).any (fun p => historyCheck n p)

/-- Exact finite history semantics at every depth and every word.
No globally complete sparse state bank is assumed. -/
theorem history_check_exact (n : Nat) (w : Word) :
    historyCheck n w = true ↔ ModElevenHistory n w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      exact of_decide_eq_true h
    · intro h
      exact decide_eq_true h
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
      have hv := (valid_predecessors_exact p w).mp hp
      exact ⟨p, hv.1, hv.2, (ih p).mp hc⟩
    · rintro ⟨p, hp, he, hn⟩
      exact List.any_eq_true.mpr
        ⟨p, (valid_predecessors_exact p w).mpr ⟨hp, he⟩,
          (ih p).mpr hn⟩

theorem history_ready (n : Nat) (w : Word) (h : ModElevenHistory n w) :
    ModElevenReady w := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨p, hp, he, _⟩ := h
    rw [← he]
    exact mod_eleven_ready_step p hp

theorem history_forward_closed (n : Nat) (w : Word)
    (h : ModElevenHistory n w) :
    ModElevenHistory n (stepWord w) := by
  induction n generalizing w with
  | zero => exact mod_eleven_ready_step w h
  | succ n ih =>
    obtain ⟨p, hp, he, hn⟩ := h
    have hw : ModElevenReady w := by
      rw [← he]
      exact mod_eleven_ready_step p hp
    have hh : ModElevenHistory n w := by
      rw [← he]
      exact ih p hn
    exact ⟨w, hw, rfl, hh⟩

theorem history_original_forward_closed (n L : Nat) (q : Nat → Nat)
    (ha : Admissible L q)
    (h : ModElevenHistory n (foldPrefix L q)) :
    ModElevenHistory n
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := history_forward_closed n (foldPrefix L q) h
  simpa only [P196.OriginalArithmeticGuard.stepWord_foldPrefix ha] using hs

theorem history_supplies_third (n : Nat) (w : Word)
    (h : ModElevenHistory (n + 3) w) : ThirdModElevenImage w := by
  obtain ⟨p2, hp2, he2, h2⟩ := h
  obtain ⟨p1, hp1, he1, h1⟩ := h2
  obtain ⟨p0, hp0, he0, _⟩ := h1
  exact ⟨p0, p1, p2, hp0.1, hp0.2, hp1.1, hp2.1, he0, he1, he2⟩

/- Each finite certificate reduces only one predecessor layer.
The depth-ten conclusion is assembled from opaque proved rows. -/
private theorem h10_false_from_parent_cover
    (n : Nat) (w : Word) (ps : List Word)
    (hcover : (predecessors w).all
      (fun p => decide (V p % 11 = 0 → p ∈ ps)) = true)
    (hchildren : ∀ p, p ∈ ps → historyCheck n p = false) :
    historyCheck (n + 1) w = false := by
  cases h : historyCheck (n + 1) w with
  | false => rfl
  | true =>
    change (validPredecessors w).any (fun p => historyCheck n p) = true at h
    obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
    have hv := (valid_predecessors_exact p w).mp hp
    have hm : p ∈ predecessors w := (List.mem_filter.mp hp).1
    have himp : V p % 11 = 0 → p ∈ ps :=
      of_decide_eq_true (List.all_eq_true.mp hcover p hm)
    have hf : historyCheck n p = false := hchildren p (himp hv.1.2)
    have hbad : false = true := hf.symm.trans hc
    cases hbad

private theorem h10_true_from_parent
    (n : Nat) (p w : Word) (hp : ModElevenReady p)
    (he : stepWord p = w) (hh : historyCheck n p = true) :
    historyCheck (n + 1) w = true := by
  change (validPredecessors w).any (fun v => historyCheck n v) = true
  exact List.any_eq_true.mpr
    ⟨p, (valid_predecessors_exact p w).mpr ⟨hp, he⟩, hh⟩

private theorem h10_parent_cover_000 :
    (predecessors ⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_001 :
    (predecessors ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_002 :
    (predecessors ⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_003 :
    (predecessors ⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_004 :
    (predecessors ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_005 :
    (predecessors ⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_006 :
    (predecessors ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_007 :
    (predecessors ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_008 :
    (predecessors ⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_009 :
    (predecessors ⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_010 :
    (predecessors ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_011 :
    (predecessors ⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_012 :
    (predecessors ⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_013 :
    (predecessors ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_014 :
    (predecessors ⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_015 :
    (predecessors ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_016 :
    (predecessors ⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_017 :
    (predecessors ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_018 :
    (predecessors ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_019 :
    (predecessors ⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_020 :
    (predecessors ⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_021 :
    (predecessors ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_022 :
    (predecessors ⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_023 :
    (predecessors ⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_024 :
    (predecessors ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_025 :
    (predecessors ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_026 :
    (predecessors ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_027 :
    (predecessors ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩, ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩, ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩, ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩, ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩, ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩, ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩, ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩, ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩, ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩, ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩, ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_028 :
    (predecessors ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_029 :
    (predecessors ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_030 :
    (predecessors ⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_031 :
    (predecessors ⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_032 :
    (predecessors ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_033 :
    (predecessors ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_034 :
    (predecessors ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_035 :
    (predecessors ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_036 :
    (predecessors ⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_037 :
    (predecessors ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_038 :
    (predecessors ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_039 :
    (predecessors ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_040 :
    (predecessors ⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_041 :
    (predecessors ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_042 :
    (predecessors ⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_043 :
    (predecessors ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_044 :
    (predecessors ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_045 :
    (predecessors ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_046 :
    (predecessors ⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_047 :
    (predecessors ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_048 :
    (predecessors ⟨[6, 4, 10, 9, 3, 14, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_049 :
    (predecessors ⟨[12, 9, 0, 9, 8, 9, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 9, 3, 14, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_050 :
    (predecessors ⟨[6, 4, 10, 4, 4, 9, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_051 :
    (predecessors ⟨[12, 9, 0, 9, 8, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 4, 4, 9, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_052 :
    (predecessors ⟨[12, 9, 0, 9, 8, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_053 :
    (predecessors ⟨[3, 2, 5, 4, 7, 2, 2], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_054 :
    (predecessors ⟨[6, 4, 10, 8, 14, 4, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 4, 7, 2, 2], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_055 :
    (predecessors ⟨[12, 9, 0, 18, 8, 9, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 14, 4, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_056 :
    (predecessors ⟨[12, 9, 0, 18, 8, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_057 :
    (predecessors ⟨[1, 11, 2, 2, 3, 12, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_058 :
    (predecessors ⟨[3, 2, 5, 4, 7, 4, 9], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 2, 3, 12, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_059 :
    (predecessors ⟨[6, 4, 10, 8, 14, 8, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 4, 7, 4, 9], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_060 :
    (predecessors ⟨[12, 9, 0, 18, 8, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 14, 8, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_061 :
    (predecessors ⟨[6, 4, 10, 8, 18, 18, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_062 :
    (predecessors ⟨[12, 9, 0, 18, 17, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 8, 18, 18, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_063 :
    (predecessors ⟨[12, 9, 0, 18, 17, 18, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_064 :
    (predecessors ⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩, ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩, ⟨[12, 9, 0, 9, 8, 9, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 8, 9, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 17, 18, 8], none⟩, ⟨[12, 9, 0, 18, 17, 18, 17], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_065 :
    (predecessors ⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_066 :
    (predecessors ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_067 :
    (predecessors ⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_068 :
    (predecessors ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_069 :
    (predecessors ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_070 :
    (predecessors ⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_071 :
    (predecessors ⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_072 :
    (predecessors ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_073 :
    (predecessors ⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_074 :
    (predecessors ⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_075 :
    (predecessors ⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_076 :
    (predecessors ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_077 :
    (predecessors ⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_078 :
    (predecessors ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_079 :
    (predecessors ⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_080 :
    (predecessors ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_081 :
    (predecessors ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_082 :
    (predecessors ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩, ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩, ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩, ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩, ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩, ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩, ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩, ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩, ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩, ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩, ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩, ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩, ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩, ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩, ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩, ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩, ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩, ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_083 :
    (predecessors ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_084 :
    (predecessors ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_085 :
    (predecessors ⟨[1, 10, 7, 0, 18, 0, 18], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_086 :
    (predecessors ⟨[3, 0, 15, 1, 16, 2, 16], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 10, 7, 0, 18, 0, 18], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_087 :
    (predecessors ⟨[6, 1, 10, 4, 12, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 15, 1, 16, 2, 16], some 6⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_088 :
    (predecessors ⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 1, 10, 4, 12, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_089 :
    (predecessors ⟨[6, 6, 0, 0, 12, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_090 :
    (predecessors ⟨[12, 12, 0, 1, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 0, 0, 12, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_091 :
    (predecessors ⟨[3, 3, 0, 2, 11, 0, 16], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_092 :
    (predecessors ⟨[6, 6, 0, 5, 2, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 0, 2, 11, 0, 16], some 6⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_093 :
    (predecessors ⟨[12, 12, 0, 10, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 0, 5, 2, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_094 :
    (predecessors ⟨[12, 12, 0, 10, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_095 :
    (predecessors ⟨[12, 12, 0, 10, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_096 :
    (predecessors ⟨[12, 12, 9, 10, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_097 :
    (predecessors ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩, ⟨[12, 12, 0, 1, 4, 14, 5], some 10⟩, ⟨[12, 12, 0, 10, 4, 5, 5], some 10⟩, ⟨[12, 12, 0, 10, 4, 14, 14], some 10⟩, ⟨[12, 12, 0, 10, 13, 14, 5], some 10⟩, ⟨[12, 12, 9, 10, 4, 14, 5], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_098 :
    (predecessors ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_099 :
    (predecessors ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_100 :
    (predecessors ⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_101 :
    (predecessors ⟨[13, 0, 2, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_102 :
    (predecessors ⟨[3, 5, 0, 5, 8, 3, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_103 :
    (predecessors ⟨[6, 10, 0, 10, 16, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 5, 0, 5, 8, 3, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_104 :
    (predecessors ⟨[13, 0, 2, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 0, 10, 16, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_105 :
    (predecessors ⟨[6, 10, 0, 15, 6, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_106 :
    (predecessors ⟨[13, 0, 2, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 0, 15, 6, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_107 :
    (predecessors ⟨[13, 0, 11, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_108 :
    (predecessors ⟨[6, 1, 0, 4, 17, 13, 0], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_109 :
    (predecessors ⟨[12, 2, 0, 9, 15, 7, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 1, 0, 4, 17, 13, 0], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_110 :
    (predecessors ⟨[12, 2, 0, 9, 15, 7, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_111 :
    (predecessors ⟨[12, 2, 0, 9, 15, 16, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_112 :
    (predecessors ⟨[6, 1, 0, 4, 17, 17, 14], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_113 :
    (predecessors ⟨[12, 2, 0, 9, 15, 16, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 1, 0, 4, 17, 17, 14], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_114 :
    (predecessors ⟨[1, 11, 7, 2, 1, 15, 16], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_115 :
    (predecessors ⟨[3, 2, 15, 4, 3, 11, 14], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 7, 2, 1, 15, 16], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_116 :
    (predecessors ⟨[6, 5, 10, 9, 7, 3, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 15, 4, 3, 11, 14], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_117 :
    (predecessors ⟨[12, 11, 0, 9, 15, 7, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 10, 9, 7, 3, 10], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_118 :
    (predecessors ⟨[6, 5, 10, 4, 7, 13, 14], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_119 :
    (predecessors ⟨[12, 11, 0, 9, 15, 7, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 10, 4, 7, 13, 14], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_120 :
    (predecessors ⟨[3, 2, 15, 1, 13, 18, 9], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_121 :
    (predecessors ⟨[6, 5, 10, 4, 7, 18, 0], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 15, 1, 13, 18, 9], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_122 :
    (predecessors ⟨[12, 11, 0, 9, 15, 16, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 10, 4, 7, 18, 0], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_123 :
    (predecessors ⟨[3, 2, 15, 4, 3, 14, 2], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_124 :
    (predecessors ⟨[6, 5, 10, 9, 7, 8, 5], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 15, 4, 3, 14, 2], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_125 :
    (predecessors ⟨[12, 11, 0, 9, 15, 16, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 10, 9, 7, 8, 5], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_126 :
    (predecessors ⟨[3, 5, 2, 10, 5, 13, 8], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 2, 0, 9, 15, 7, 1], none⟩, ⟨[12, 2, 0, 9, 15, 7, 10], none⟩, ⟨[12, 2, 0, 9, 15, 16, 1], none⟩, ⟨[12, 2, 0, 9, 15, 16, 10], none⟩, ⟨[12, 11, 0, 9, 15, 7, 1], none⟩, ⟨[12, 11, 0, 9, 15, 7, 10], none⟩, ⟨[12, 11, 0, 9, 15, 16, 1], none⟩, ⟨[12, 11, 0, 9, 15, 16, 10], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_127 :
    (predecessors ⟨[6, 10, 5, 0, 12, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 5, 2, 10, 5, 13, 8], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_128 :
    (predecessors ⟨[13, 0, 11, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 5, 0, 12, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_129 :
    (predecessors ⟨[3, 5, 2, 10, 7, 18, 5], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_130 :
    (predecessors ⟨[6, 10, 5, 0, 16, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 5, 2, 10, 7, 18, 5], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_131 :
    (predecessors ⟨[13, 0, 11, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 5, 0, 16, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_132 :
    (predecessors ⟨[6, 10, 5, 5, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_133 :
    (predecessors ⟨[13, 0, 11, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 5, 5, 2, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_134 :
    (predecessors ⟨[6, 10, 5, 5, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_135 :
    (predecessors ⟨[13, 0, 11, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 5, 5, 6, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_136 :
    (predecessors ⟨[13, 0, 11, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_137 :
    (predecessors ⟨[3, 4, 17, 14, 10, 5, 18], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_138 :
    (predecessors ⟨[6, 9, 15, 10, 1, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 4, 17, 14, 10, 5, 18], some 6⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_139 :
    (predecessors ⟨[3, 7, 7, 10, 0, 11, 8], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_140 :
    (predecessors ⟨[6, 14, 15, 0, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 7, 7, 10, 0, 11, 8], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_141 :
    (predecessors ⟨[13, 9, 11, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 9, 15, 10, 1, 12, 16], some 14⟩, ⟨[6, 14, 15, 0, 2, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_142 :
    (predecessors ⟨[1, 12, 8, 7, 6, 5, 7], some 18⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_143 :
    (predecessors ⟨[3, 4, 17, 14, 12, 10, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 12, 8, 7, 6, 5, 7], some 18⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_144 :
    (predecessors ⟨[6, 9, 15, 10, 6, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 4, 17, 14, 12, 10, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_145 :
    (predecessors ⟨[3, 7, 7, 10, 2, 16, 5], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_146 :
    (predecessors ⟨[6, 14, 15, 0, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 7, 7, 10, 2, 16, 5], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_147 :
    (predecessors ⟨[13, 9, 11, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 9, 15, 10, 6, 2, 12], some 14⟩, ⟨[6, 14, 15, 0, 6, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_148 :
    (predecessors ⟨[13, 9, 11, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_149 :
    (predecessors ⟨[13, 9, 11, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_150 :
    (predecessors ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩, ⟨[13, 0, 2, 1, 13, 5, 5], some 10⟩, ⟨[13, 0, 2, 1, 13, 14, 14], some 10⟩, ⟨[13, 0, 2, 10, 13, 5, 14], some 10⟩, ⟨[13, 0, 11, 1, 4, 5, 5], some 10⟩, ⟨[13, 0, 11, 1, 4, 14, 14], some 10⟩, ⟨[13, 0, 11, 1, 13, 14, 5], some 10⟩, ⟨[13, 0, 11, 10, 4, 5, 14], some 10⟩, ⟨[13, 0, 11, 10, 13, 5, 5], some 10⟩, ⟨[13, 0, 11, 10, 13, 14, 14], some 10⟩, ⟨[13, 9, 11, 1, 4, 5, 14], some 10⟩, ⟨[13, 9, 11, 1, 13, 5, 5], some 10⟩, ⟨[13, 9, 11, 1, 13, 14, 14], some 10⟩, ⟨[13, 9, 11, 10, 13, 5, 14], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_151 :
    (predecessors ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_152 :
    (predecessors ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_153 :
    (predecessors ⟨[3, 0, 0, 10, 10, 10, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_154 :
    (predecessors ⟨[6, 0, 1, 1, 2, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 0, 10, 10, 10, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_155 :
    (predecessors ⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 1, 2, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_156 :
    (predecessors ⟨[12, 0, 2, 2, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_157 :
    (predecessors ⟨[12, 0, 2, 2, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_158 :
    (predecessors ⟨[12, 0, 2, 11, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_159 :
    (predecessors ⟨[12, 0, 2, 11, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_160 :
    (predecessors ⟨[3, 0, 0, 12, 17, 17, 17], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_161 :
    (predecessors ⟨[6, 0, 1, 5, 16, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 0, 12, 17, 17, 17], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_162 :
    (predecessors ⟨[12, 0, 2, 11, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 5, 16, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_163 :
    (predecessors ⟨[12, 0, 11, 2, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_164 :
    (predecessors ⟨[12, 0, 11, 11, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_165 :
    (predecessors ⟨[3, 0, 2, 17, 15, 7, 18], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_166 :
    (predecessors ⟨[6, 0, 5, 15, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 2, 17, 15, 7, 18], some 6⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_167 :
    (predecessors ⟨[12, 0, 11, 11, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 5, 15, 11, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_168 :
    (predecessors ⟨[3, 0, 2, 17, 17, 12, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_169 :
    (predecessors ⟨[6, 0, 5, 15, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 2, 17, 17, 12, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_170 :
    (predecessors ⟨[12, 0, 11, 11, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 5, 15, 16, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_171 :
    (predecessors ⟨[12, 9, 11, 2, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_172 :
    (predecessors ⟨[6, 4, 15, 10, 11, 16, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_173 :
    (predecessors ⟨[12, 9, 11, 2, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 15, 10, 11, 16, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_174 :
    (predecessors ⟨[6, 4, 15, 10, 16, 6, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_175 :
    (predecessors ⟨[12, 9, 11, 2, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 15, 10, 16, 6, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_176 :
    (predecessors ⟨[3, 2, 7, 17, 10, 5, 18], some 6⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_177 :
    (predecessors ⟨[6, 4, 15, 15, 1, 12, 16], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 7, 17, 10, 5, 18], some 6⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_178 :
    (predecessors ⟨[12, 9, 11, 11, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 15, 15, 1, 12, 16], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_179 :
    (predecessors ⟨[3, 2, 7, 17, 12, 10, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_180 :
    (predecessors ⟨[6, 4, 15, 15, 6, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 7, 17, 12, 10, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_181 :
    (predecessors ⟨[12, 9, 11, 11, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 15, 15, 6, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_182 :
    (predecessors ⟨[12, 9, 11, 11, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_183 :
    (predecessors ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩, ⟨[12, 0, 2, 2, 4, 14, 14], some 10⟩, ⟨[12, 0, 2, 2, 13, 14, 5], some 10⟩, ⟨[12, 0, 2, 11, 4, 5, 14], some 10⟩, ⟨[12, 0, 2, 11, 13, 5, 5], some 10⟩, ⟨[12, 0, 2, 11, 13, 14, 14], some 10⟩, ⟨[12, 0, 11, 2, 4, 14, 5], some 10⟩, ⟨[12, 0, 11, 11, 4, 5, 5], some 10⟩, ⟨[12, 0, 11, 11, 4, 14, 14], some 10⟩, ⟨[12, 0, 11, 11, 13, 14, 5], some 10⟩, ⟨[12, 9, 11, 2, 4, 5, 5], some 10⟩, ⟨[12, 9, 11, 2, 4, 14, 14], some 10⟩, ⟨[12, 9, 11, 2, 13, 14, 5], some 10⟩, ⟨[12, 9, 11, 11, 4, 5, 14], some 10⟩, ⟨[12, 9, 11, 11, 13, 5, 5], some 10⟩, ⟨[12, 9, 11, 11, 13, 14, 14], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_184 :
    (predecessors ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_185 :
    (predecessors ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_186 :
    (predecessors ⟨[3, 0, 5, 5, 5, 18, 5], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_187 :
    (predecessors ⟨[6, 0, 10, 10, 11, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 5, 5, 5, 18, 5], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_188 :
    (predecessors ⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 10, 10, 11, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_189 :
    (predecessors ⟨[6, 0, 10, 15, 1, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_190 :
    (predecessors ⟨[12, 1, 1, 11, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 10, 15, 1, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_191 :
    (predecessors ⟨[12, 1, 1, 11, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_192 :
    (predecessors ⟨[12, 1, 1, 11, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_193 :
    (predecessors ⟨[12, 1, 10, 11, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_194 :
    (predecessors ⟨[3, 2, 10, 5, 0, 16, 5], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_195 :
    (predecessors ⟨[6, 5, 0, 11, 1, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 10, 5, 0, 16, 5], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_196 :
    (predecessors ⟨[12, 10, 1, 2, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 0, 11, 1, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_197 :
    (predecessors ⟨[12, 10, 1, 2, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_198 :
    (predecessors ⟨[12, 10, 1, 2, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_199 :
    (predecessors ⟨[12, 10, 1, 11, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_200 :
    (predecessors ⟨[12, 10, 1, 11, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_201 :
    (predecessors ⟨[1, 11, 4, 13, 13, 11, 3], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_202 :
    (predecessors ⟨[12, 9, 0, 7, 1, 2, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_203 :
    (predecessors ⟨[6, 4, 10, 3, 0, 11, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_204 :
    (predecessors ⟨[12, 9, 0, 7, 1, 2, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 3, 0, 11, 7], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_205 :
    (predecessors ⟨[1, 11, 2, 0, 15, 3, 3], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_206 :
    (predecessors ⟨[3, 2, 5, 1, 10, 7, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 0, 15, 3, 3], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_207 :
    (predecessors ⟨[6, 4, 10, 3, 0, 15, 12], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 1, 10, 7, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_208 :
    (predecessors ⟨[12, 9, 0, 7, 1, 11, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 3, 0, 15, 12], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_209 :
    (predecessors ⟨[12, 9, 0, 7, 1, 11, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_210 :
    (predecessors ⟨[1, 11, 2, 0, 16, 4, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_211 :
    (predecessors ⟨[3, 2, 5, 1, 12, 10, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 0, 16, 4, 10], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_212 :
    (predecessors ⟨[6, 4, 10, 3, 5, 1, 3], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 1, 12, 10, 1], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_213 :
    (predecessors ⟨[12, 9, 0, 7, 10, 2, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 3, 5, 1, 3], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_214 :
    (predecessors ⟨[12, 9, 0, 7, 10, 2, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_215 :
    (predecessors ⟨[12, 9, 0, 7, 10, 11, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_216 :
    (predecessors ⟨[3, 2, 5, 1, 12, 12, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_217 :
    (predecessors ⟨[6, 4, 10, 3, 5, 5, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 1, 12, 12, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_218 :
    (predecessors ⟨[12, 9, 0, 7, 10, 11, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 3, 5, 5, 17], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_219 :
    (predecessors ⟨[6, 4, 10, 7, 10, 10, 12], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_220 :
    (predecessors ⟨[12, 9, 0, 16, 1, 2, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 7, 10, 10, 12], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_221 :
    (predecessors ⟨[12, 9, 0, 16, 1, 2, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_222 :
    (predecessors ⟨[12, 9, 0, 16, 1, 11, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_223 :
    (predecessors ⟨[6, 4, 10, 7, 10, 15, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_224 :
    (predecessors ⟨[12, 9, 0, 16, 1, 11, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 7, 10, 15, 7], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_225 :
    (predecessors ⟨[12, 9, 0, 16, 10, 2, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_226 :
    (predecessors ⟨[6, 4, 10, 7, 15, 0, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_227 :
    (predecessors ⟨[12, 9, 0, 16, 10, 2, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 7, 15, 0, 17], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_228 :
    (predecessors ⟨[3, 2, 5, 3, 17, 12, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_229 :
    (predecessors ⟨[6, 4, 10, 7, 15, 5, 3], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 3, 17, 12, 1], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_230 :
    (predecessors ⟨[12, 9, 0, 16, 10, 11, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 10, 7, 15, 5, 3], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_231 :
    (predecessors ⟨[12, 9, 0, 16, 10, 11, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_232 :
    (predecessors ⟨[3, 2, 10, 7, 8, 3, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 4, 13, 13, 11, 3], some 16⟩, ⟨[12, 9, 0, 7, 1, 2, 6], none⟩, ⟨[12, 9, 0, 7, 1, 2, 15], none⟩, ⟨[12, 9, 0, 7, 1, 11, 6], none⟩, ⟨[12, 9, 0, 7, 1, 11, 15], none⟩, ⟨[12, 9, 0, 7, 10, 2, 6], none⟩, ⟨[12, 9, 0, 7, 10, 2, 15], none⟩, ⟨[12, 9, 0, 7, 10, 11, 6], none⟩, ⟨[12, 9, 0, 7, 10, 11, 15], none⟩, ⟨[12, 9, 0, 16, 1, 2, 6], none⟩, ⟨[12, 9, 0, 16, 1, 2, 15], none⟩, ⟨[12, 9, 0, 16, 1, 11, 6], none⟩, ⟨[12, 9, 0, 16, 1, 11, 15], none⟩, ⟨[12, 9, 0, 16, 10, 2, 6], none⟩, ⟨[12, 9, 0, 16, 10, 2, 15], none⟩, ⟨[12, 9, 0, 16, 10, 11, 6], none⟩, ⟨[12, 9, 0, 16, 10, 11, 15], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_233 :
    (predecessors ⟨[6, 5, 0, 15, 16, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 10, 7, 8, 3, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_234 :
    (predecessors ⟨[12, 10, 1, 11, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 0, 15, 16, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_235 :
    (predecessors ⟨[12, 10, 10, 2, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_236 :
    (predecessors ⟨[12, 10, 10, 11, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_237 :
    (predecessors ⟨[1, 11, 5, 16, 2, 6, 14], some 0⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_238 :
    (predecessors ⟨[3, 2, 5, 14, 13, 1, 5], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_239 :
    (predecessors ⟨[6, 4, 11, 9, 7, 3, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 14, 13, 1, 5], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_240 :
    (predecessors ⟨[12, 9, 2, 9, 15, 7, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 11, 9, 7, 3, 10], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_241 :
    (predecessors ⟨[6, 4, 11, 4, 7, 13, 14], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_242 :
    (predecessors ⟨[12, 9, 2, 9, 15, 7, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 11, 4, 7, 13, 14], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_243 :
    (predecessors ⟨[1, 11, 2, 6, 1, 14, 9], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_244 :
    (predecessors ⟨[3, 2, 5, 12, 3, 9, 0], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 6, 1, 14, 9], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_245 :
    (predecessors ⟨[6, 4, 11, 4, 7, 18, 0], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 12, 3, 9, 0], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_246 :
    (predecessors ⟨[12, 9, 2, 9, 15, 16, 1], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 11, 4, 7, 18, 0], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_247 :
    (predecessors ⟨[1, 11, 2, 7, 6, 11, 15], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_248 :
    (predecessors ⟨[3, 2, 5, 14, 13, 3, 12], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 2, 7, 6, 11, 15], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_249 :
    (predecessors ⟨[6, 4, 11, 9, 7, 8, 5], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 5, 14, 13, 3, 12], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_250 :
    (predecessors ⟨[12, 9, 2, 9, 15, 16, 10], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 11, 9, 7, 8, 5], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_251 :
    (predecessors ⟨[3, 2, 12, 12, 5, 13, 8], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 5, 16, 2, 6, 14], some 0⟩, ⟨[12, 9, 2, 9, 15, 7, 1], none⟩, ⟨[12, 9, 2, 9, 15, 7, 10], none⟩, ⟨[12, 9, 2, 9, 15, 16, 1], none⟩, ⟨[12, 9, 2, 9, 15, 16, 10], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_252 :
    (predecessors ⟨[6, 5, 5, 5, 12, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 12, 5, 13, 8], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_253 :
    (predecessors ⟨[12, 10, 10, 11, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 5, 12, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_254 :
    (predecessors ⟨[1, 11, 5, 16, 3, 9, 2], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_255 :
    (predecessors ⟨[3, 2, 12, 12, 7, 18, 5], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 5, 16, 3, 9, 2], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_256 :
    (predecessors ⟨[6, 5, 5, 5, 16, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 12, 12, 7, 18, 5], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_257 :
    (predecessors ⟨[12, 10, 10, 11, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 5, 5, 5, 16, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_258 :
    (predecessors ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩, ⟨[12, 1, 1, 11, 4, 5, 5], some 10⟩, ⟨[12, 1, 1, 11, 4, 14, 14], some 10⟩, ⟨[12, 1, 1, 11, 13, 14, 5], some 10⟩, ⟨[12, 1, 10, 11, 4, 14, 5], some 10⟩, ⟨[12, 10, 1, 2, 4, 5, 5], some 10⟩, ⟨[12, 10, 1, 2, 4, 14, 14], some 10⟩, ⟨[12, 10, 1, 2, 13, 14, 5], some 10⟩, ⟨[12, 10, 1, 11, 4, 5, 14], some 10⟩, ⟨[12, 10, 1, 11, 13, 5, 5], some 10⟩, ⟨[12, 10, 1, 11, 13, 14, 14], some 10⟩, ⟨[12, 10, 10, 2, 4, 14, 5], some 10⟩, ⟨[12, 10, 10, 11, 4, 5, 5], some 10⟩, ⟨[12, 10, 10, 11, 4, 14, 14], some 10⟩, ⟨[12, 10, 10, 11, 13, 14, 5], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_259 :
    (predecessors ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_260 :
    (predecessors ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_261 :
    (predecessors ⟨[3, 5, 4, 15, 5, 8, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_262 :
    (predecessors ⟨[6, 10, 9, 10, 11, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 5, 4, 15, 5, 8, 6], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_263 :
    (predecessors ⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 9, 10, 11, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_264 :
    (predecessors ⟨[6, 10, 9, 15, 1, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_265 :
    (predecessors ⟨[13, 1, 0, 11, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 10, 9, 15, 1, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_266 :
    (predecessors ⟨[13, 1, 0, 11, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_267 :
    (predecessors ⟨[13, 1, 0, 11, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_268 :
    (predecessors ⟨[13, 10, 0, 2, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_269 :
    (predecessors ⟨[13, 10, 0, 2, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_270 :
    (predecessors ⟨[13, 10, 0, 2, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_271 :
    (predecessors ⟨[13, 10, 0, 11, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_272 :
    (predecessors ⟨[13, 10, 0, 11, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_273 :
    (predecessors ⟨[13, 10, 0, 11, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_274 :
    (predecessors ⟨[6, 2, 2, 13, 11, 3, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_275 :
    (predecessors ⟨[12, 4, 5, 7, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 13, 11, 3, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_276 :
    (predecessors ⟨[12, 4, 5, 7, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_277 :
    (predecessors ⟨[12, 4, 5, 7, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_278 :
    (predecessors ⟨[6, 2, 2, 13, 11, 7, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_279 :
    (predecessors ⟨[12, 4, 5, 7, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 13, 11, 7, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_280 :
    (predecessors ⟨[12, 4, 5, 7, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_281 :
    (predecessors ⟨[6, 2, 2, 13, 15, 13, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_282 :
    (predecessors ⟨[12, 4, 5, 7, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 13, 15, 13, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_283 :
    (predecessors ⟨[1, 10, 10, 2, 18, 18, 12], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_284 :
    (predecessors ⟨[3, 1, 1, 6, 17, 18, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 10, 10, 2, 18, 18, 12], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_285 :
    (predecessors ⟨[6, 2, 2, 13, 15, 17, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 1, 1, 6, 17, 18, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_286 :
    (predecessors ⟨[12, 4, 5, 7, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 13, 15, 17, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_287 :
    (predecessors ⟨[12, 4, 5, 7, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_288 :
    (predecessors ⟨[12, 4, 5, 16, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_289 :
    (predecessors ⟨[3, 1, 1, 9, 0, 11, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_290 :
    (predecessors ⟨[6, 2, 2, 18, 1, 3, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 1, 1, 9, 0, 11, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_291 :
    (predecessors ⟨[12, 4, 5, 16, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 18, 1, 3, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_292 :
    (predecessors ⟨[6, 2, 2, 18, 1, 8, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_293 :
    (predecessors ⟨[12, 4, 5, 16, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 18, 1, 8, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_294 :
    (predecessors ⟨[12, 4, 5, 16, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_295 :
    (predecessors ⟨[6, 2, 2, 18, 5, 13, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_296 :
    (predecessors ⟨[12, 4, 5, 16, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 18, 5, 13, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_297 :
    (predecessors ⟨[12, 4, 5, 16, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_298 :
    (predecessors ⟨[12, 4, 5, 16, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_299 :
    (predecessors ⟨[6, 2, 2, 18, 5, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_300 :
    (predecessors ⟨[12, 4, 5, 16, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 2, 18, 5, 18, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_301 :
    (predecessors ⟨[12, 4, 14, 7, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_302 :
    (predecessors ⟨[3, 1, 3, 11, 15, 6, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_303 :
    (predecessors ⟨[6, 2, 7, 3, 11, 13, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 1, 3, 11, 15, 6, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_304 :
    (predecessors ⟨[12, 4, 14, 7, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 3, 11, 13, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_305 :
    (predecessors ⟨[6, 2, 7, 3, 11, 17, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_306 :
    (predecessors ⟨[12, 4, 14, 7, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 3, 11, 17, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_307 :
    (predecessors ⟨[12, 4, 14, 7, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_308 :
    (predecessors ⟨[6, 2, 7, 3, 16, 3, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_309 :
    (predecessors ⟨[12, 4, 14, 7, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 3, 16, 3, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_310 :
    (predecessors ⟨[12, 4, 14, 7, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_311 :
    (predecessors ⟨[12, 4, 14, 7, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_312 :
    (predecessors ⟨[6, 2, 7, 3, 16, 7, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_313 :
    (predecessors ⟨[12, 4, 14, 7, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 3, 16, 7, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_314 :
    (predecessors ⟨[3, 1, 3, 14, 0, 6, 16], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_315 :
    (predecessors ⟨[6, 2, 7, 8, 1, 13, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 1, 3, 14, 0, 6, 16], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_316 :
    (predecessors ⟨[12, 4, 14, 16, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 8, 1, 13, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_317 :
    (predecessors ⟨[12, 4, 14, 16, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_318 :
    (predecessors ⟨[12, 4, 14, 16, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_319 :
    (predecessors ⟨[1, 10, 11, 6, 10, 4, 2], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_320 :
    (predecessors ⟨[3, 1, 3, 14, 0, 9, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 10, 11, 6, 10, 4, 2], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_321 :
    (predecessors ⟨[6, 2, 7, 8, 1, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 1, 3, 14, 0, 9, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_322 :
    (predecessors ⟨[12, 4, 14, 16, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 8, 1, 18, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_323 :
    (predecessors ⟨[12, 4, 14, 16, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_324 :
    (predecessors ⟨[1, 10, 11, 6, 11, 5, 9], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_325 :
    (predecessors ⟨[3, 1, 3, 14, 2, 11, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 10, 11, 6, 11, 5, 9], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_326 :
    (predecessors ⟨[6, 2, 7, 8, 6, 3, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 1, 3, 14, 2, 11, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_327 :
    (predecessors ⟨[12, 4, 14, 16, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 8, 6, 3, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_328 :
    (predecessors ⟨[6, 2, 7, 8, 6, 8, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_329 :
    (predecessors ⟨[12, 4, 14, 16, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 2, 7, 8, 6, 8, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_330 :
    (predecessors ⟨[12, 4, 14, 16, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_331 :
    (predecessors ⟨[12, 13, 5, 7, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_332 :
    (predecessors ⟨[6, 6, 12, 13, 1, 3, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_333 :
    (predecessors ⟨[12, 13, 5, 7, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 13, 1, 3, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_334 :
    (predecessors ⟨[1, 11, 12, 12, 14, 16, 5], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_335 :
    (predecessors ⟨[3, 3, 6, 6, 10, 13, 11], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 12, 12, 14, 16, 5], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_336 :
    (predecessors ⟨[6, 6, 12, 13, 1, 8, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 6, 6, 10, 13, 11], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_337 :
    (predecessors ⟨[12, 13, 5, 7, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 13, 1, 8, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_338 :
    (predecessors ⟨[12, 13, 5, 7, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_339 :
    (predecessors ⟨[1, 11, 12, 12, 15, 17, 12], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_340 :
    (predecessors ⟨[3, 3, 6, 6, 12, 16, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 12, 12, 15, 17, 12], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_341 :
    (predecessors ⟨[6, 6, 12, 13, 5, 13, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 6, 6, 12, 16, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_342 :
    (predecessors ⟨[12, 13, 5, 7, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 13, 5, 13, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_343 :
    (predecessors ⟨[12, 13, 5, 7, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_344 :
    (predecessors ⟨[12, 13, 5, 7, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_345 :
    (predecessors ⟨[3, 3, 6, 6, 12, 18, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_346 :
    (predecessors ⟨[6, 6, 12, 13, 5, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 6, 6, 12, 18, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_347 :
    (predecessors ⟨[12, 13, 5, 7, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 13, 5, 18, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_348 :
    (predecessors ⟨[6, 6, 12, 17, 11, 3, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_349 :
    (predecessors ⟨[12, 13, 5, 16, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 17, 11, 3, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_350 :
    (predecessors ⟨[12, 13, 5, 16, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_351 :
    (predecessors ⟨[12, 13, 5, 16, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_352 :
    (predecessors ⟨[6, 6, 12, 17, 11, 7, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_353 :
    (predecessors ⟨[12, 13, 5, 16, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 17, 11, 7, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_354 :
    (predecessors ⟨[12, 13, 5, 16, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_355 :
    (predecessors ⟨[6, 6, 12, 17, 15, 13, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_356 :
    (predecessors ⟨[12, 13, 5, 16, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 17, 15, 13, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_357 :
    (predecessors ⟨[3, 3, 6, 8, 17, 18, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_358 :
    (predecessors ⟨[6, 6, 12, 17, 15, 17, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 6, 8, 17, 18, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_359 :
    (predecessors ⟨[12, 13, 5, 16, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 12, 17, 15, 17, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_360 :
    (predecessors ⟨[12, 13, 5, 16, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_361 :
    (predecessors ⟨[6, 6, 17, 3, 1, 13, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_362 :
    (predecessors ⟨[12, 13, 14, 7, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 3, 1, 13, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_363 :
    (predecessors ⟨[12, 13, 14, 7, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_364 :
    (predecessors ⟨[12, 13, 14, 7, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_365 :
    (predecessors ⟨[6, 6, 17, 3, 1, 18, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_366 :
    (predecessors ⟨[12, 13, 14, 7, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 3, 1, 18, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_367 :
    (predecessors ⟨[12, 13, 14, 7, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_368 :
    (predecessors ⟨[6, 6, 17, 3, 6, 3, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_369 :
    (predecessors ⟨[12, 13, 14, 7, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 3, 6, 3, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_370 :
    (predecessors ⟨[3, 3, 8, 11, 12, 13, 11], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_371 :
    (predecessors ⟨[6, 6, 17, 3, 6, 8, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 8, 11, 12, 13, 11], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_372 :
    (predecessors ⟨[12, 13, 14, 7, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 3, 6, 8, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_373 :
    (predecessors ⟨[12, 13, 14, 7, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_374 :
    (predecessors ⟨[12, 13, 14, 16, 3, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_375 :
    (predecessors ⟨[1, 11, 13, 16, 7, 3, 2], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_376 :
    (predecessors ⟨[3, 3, 8, 13, 15, 6, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 11, 13, 16, 7, 3, 2], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_377 :
    (predecessors ⟨[6, 6, 17, 7, 11, 13, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 3, 8, 13, 15, 6, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_378 :
    (predecessors ⟨[12, 13, 14, 16, 3, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 7, 11, 13, 8], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_379 :
    (predecessors ⟨[6, 6, 17, 7, 11, 17, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_380 :
    (predecessors ⟨[12, 13, 14, 16, 3, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 7, 11, 17, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_381 :
    (predecessors ⟨[12, 13, 14, 16, 3, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_382 :
    (predecessors ⟨[6, 6, 17, 7, 16, 3, 4], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_383 :
    (predecessors ⟨[12, 13, 14, 16, 12, 7, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 7, 16, 3, 4], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_384 :
    (predecessors ⟨[12, 13, 14, 16, 12, 7, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_385 :
    (predecessors ⟨[12, 13, 14, 16, 12, 16, 8], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_386 :
    (predecessors ⟨[6, 6, 17, 7, 16, 7, 18], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_387 :
    (predecessors ⟨[12, 13, 14, 16, 12, 16, 17], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 6, 17, 7, 16, 7, 18], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_388 :
    (predecessors ⟨[3, 7, 9, 12, 10, 10, 15], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[12, 4, 5, 7, 3, 7, 8], none⟩, ⟨[12, 4, 5, 7, 3, 7, 17], none⟩, ⟨[12, 4, 5, 7, 3, 16, 8], none⟩, ⟨[12, 4, 5, 7, 3, 16, 17], none⟩, ⟨[12, 4, 5, 7, 12, 7, 8], none⟩, ⟨[12, 4, 5, 7, 12, 7, 17], none⟩, ⟨[12, 4, 5, 7, 12, 16, 8], none⟩, ⟨[12, 4, 5, 7, 12, 16, 17], none⟩, ⟨[12, 4, 5, 16, 3, 7, 8], none⟩, ⟨[12, 4, 5, 16, 3, 7, 17], none⟩, ⟨[12, 4, 5, 16, 3, 16, 8], none⟩, ⟨[12, 4, 5, 16, 3, 16, 17], none⟩, ⟨[12, 4, 5, 16, 12, 7, 8], none⟩, ⟨[12, 4, 5, 16, 12, 7, 17], none⟩, ⟨[12, 4, 5, 16, 12, 16, 8], none⟩, ⟨[12, 4, 5, 16, 12, 16, 17], none⟩, ⟨[12, 4, 14, 7, 3, 7, 8], none⟩, ⟨[12, 4, 14, 7, 3, 7, 17], none⟩, ⟨[12, 4, 14, 7, 3, 16, 8], none⟩, ⟨[12, 4, 14, 7, 3, 16, 17], none⟩, ⟨[12, 4, 14, 7, 12, 7, 8], none⟩, ⟨[12, 4, 14, 7, 12, 7, 17], none⟩, ⟨[12, 4, 14, 7, 12, 16, 8], none⟩, ⟨[12, 4, 14, 7, 12, 16, 17], none⟩, ⟨[12, 4, 14, 16, 3, 7, 8], none⟩, ⟨[12, 4, 14, 16, 3, 7, 17], none⟩, ⟨[12, 4, 14, 16, 3, 16, 8], none⟩, ⟨[12, 4, 14, 16, 3, 16, 17], none⟩, ⟨[12, 4, 14, 16, 12, 7, 8], none⟩, ⟨[12, 4, 14, 16, 12, 7, 17], none⟩, ⟨[12, 4, 14, 16, 12, 16, 8], none⟩, ⟨[12, 4, 14, 16, 12, 16, 17], none⟩, ⟨[12, 13, 5, 7, 3, 7, 8], none⟩, ⟨[12, 13, 5, 7, 3, 7, 17], none⟩, ⟨[12, 13, 5, 7, 3, 16, 8], none⟩, ⟨[12, 13, 5, 7, 3, 16, 17], none⟩, ⟨[12, 13, 5, 7, 12, 7, 8], none⟩, ⟨[12, 13, 5, 7, 12, 7, 17], none⟩, ⟨[12, 13, 5, 7, 12, 16, 8], none⟩, ⟨[12, 13, 5, 7, 12, 16, 17], none⟩, ⟨[12, 13, 5, 16, 3, 7, 8], none⟩, ⟨[12, 13, 5, 16, 3, 7, 17], none⟩, ⟨[12, 13, 5, 16, 3, 16, 8], none⟩, ⟨[12, 13, 5, 16, 3, 16, 17], none⟩, ⟨[12, 13, 5, 16, 12, 7, 8], none⟩, ⟨[12, 13, 5, 16, 12, 7, 17], none⟩, ⟨[12, 13, 5, 16, 12, 16, 8], none⟩, ⟨[12, 13, 5, 16, 12, 16, 17], none⟩, ⟨[12, 13, 14, 7, 3, 7, 8], none⟩, ⟨[12, 13, 14, 7, 3, 7, 17], none⟩, ⟨[12, 13, 14, 7, 3, 16, 8], none⟩, ⟨[12, 13, 14, 7, 3, 16, 17], none⟩, ⟨[12, 13, 14, 7, 12, 7, 8], none⟩, ⟨[12, 13, 14, 7, 12, 7, 17], none⟩, ⟨[12, 13, 14, 7, 12, 16, 8], none⟩, ⟨[12, 13, 14, 7, 12, 16, 17], none⟩, ⟨[12, 13, 14, 16, 3, 7, 8], none⟩, ⟨[12, 13, 14, 16, 3, 7, 17], none⟩, ⟨[12, 13, 14, 16, 3, 16, 8], none⟩, ⟨[12, 13, 14, 16, 3, 16, 17], none⟩, ⟨[12, 13, 14, 16, 12, 7, 8], none⟩, ⟨[12, 13, 14, 16, 12, 7, 17], none⟩, ⟨[12, 13, 14, 16, 12, 16, 8], none⟩, ⟨[12, 13, 14, 16, 12, 16, 17], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_389 :
    (predecessors ⟨[6, 15, 9, 5, 2, 2, 12], some 14⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 7, 9, 12, 10, 10, 15], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_390 :
    (predecessors ⟨[13, 10, 9, 11, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 15, 9, 5, 2, 2, 12], some 14⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_391 :
    (predecessors ⟨[1, 13, 15, 10, 12, 11, 3], some 16⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_392 :
    (predecessors ⟨[3, 7, 12, 2, 6, 3, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 13, 15, 10, 12, 11, 3], some 16⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_393 :
    (predecessors ⟨[6, 15, 4, 5, 12, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 7, 12, 2, 6, 3, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_394 :
    (predecessors ⟨[13, 10, 9, 11, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 15, 4, 5, 12, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_395 :
    (predecessors ⟨[1, 13, 15, 10, 13, 13, 12], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_396 :
    (predecessors ⟨[3, 7, 12, 2, 8, 8, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[1, 13, 15, 10, 13, 13, 12], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_397 :
    (predecessors ⟨[6, 15, 4, 5, 16, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 7, 12, 2, 8, 8, 6], some 2⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_398 :
    (predecessors ⟨[13, 10, 9, 11, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 15, 4, 5, 16, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_399 :
    (predecessors ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩, ⟨[13, 1, 0, 11, 4, 5, 5], some 10⟩, ⟨[13, 1, 0, 11, 4, 14, 14], some 10⟩, ⟨[13, 1, 0, 11, 13, 14, 5], some 10⟩, ⟨[13, 10, 0, 2, 4, 5, 5], some 10⟩, ⟨[13, 10, 0, 2, 4, 14, 14], some 10⟩, ⟨[13, 10, 0, 2, 13, 14, 5], some 10⟩, ⟨[13, 10, 0, 11, 4, 5, 14], some 10⟩, ⟨[13, 10, 0, 11, 13, 5, 5], some 10⟩, ⟨[13, 10, 0, 11, 13, 14, 14], some 10⟩, ⟨[13, 10, 9, 11, 4, 5, 5], some 10⟩, ⟨[13, 10, 9, 11, 4, 14, 14], some 10⟩, ⟨[13, 10, 9, 11, 13, 14, 5], some 10⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_400 :
    (predecessors ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_parent_cover_401 :
    (predecessors ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩] : List Word))) = true := by
  decide +kernel

private theorem h10_negative_000 :
    historyCheck 7 ⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩
    [] h10_parent_cover_000
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_001 :
    historyCheck 7 ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩
    [] h10_parent_cover_001
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_002 :
    historyCheck 5 ⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩
    [] h10_parent_cover_002
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_003 :
    historyCheck 6 ⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩
    [⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩] h10_parent_cover_003
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_002

private theorem h10_negative_004 :
    historyCheck 7 ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩
    [⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩] h10_parent_cover_004
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_003

private theorem h10_negative_005 :
    historyCheck 6 ⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩
    [] h10_parent_cover_005
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_006 :
    historyCheck 7 ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩
    [⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩] h10_parent_cover_006
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_005

private theorem h10_negative_007 :
    historyCheck 7 ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩
    [] h10_parent_cover_007
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_008 :
    historyCheck 5 ⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩
    [] h10_parent_cover_008
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_009 :
    historyCheck 6 ⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩
    [⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩] h10_parent_cover_009
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_008

private theorem h10_negative_010 :
    historyCheck 7 ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩
    [⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩] h10_parent_cover_010
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_009

private theorem h10_negative_011 :
    historyCheck 5 ⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩
    [] h10_parent_cover_011
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_012 :
    historyCheck 6 ⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩
    [⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩] h10_parent_cover_012
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_011

private theorem h10_negative_013 :
    historyCheck 7 ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩
    [⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩] h10_parent_cover_013
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_012

private theorem h10_negative_014 :
    historyCheck 6 ⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩
    [] h10_parent_cover_014
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_015 :
    historyCheck 7 ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩
    [⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩] h10_parent_cover_015
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_014

private theorem h10_negative_016 :
    historyCheck 6 ⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩
    [] h10_parent_cover_016
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_017 :
    historyCheck 7 ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩
    [⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩] h10_parent_cover_017
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_016

private theorem h10_negative_018 :
    historyCheck 7 ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩
    [] h10_parent_cover_018
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_019 :
    historyCheck 5 ⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩
    [] h10_parent_cover_019
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_020 :
    historyCheck 6 ⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩
    [⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩] h10_parent_cover_020
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_019

private theorem h10_negative_021 :
    historyCheck 7 ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩
    [⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩] h10_parent_cover_021
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_020

private theorem h10_negative_022 :
    historyCheck 5 ⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩
    [] h10_parent_cover_022
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_023 :
    historyCheck 6 ⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩
    [⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩] h10_parent_cover_023
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_022

private theorem h10_negative_024 :
    historyCheck 7 ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩
    [⟨[6, 4, 16, 0, 6, 12, 12], some 4⟩] h10_parent_cover_024
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_023

private theorem h10_negative_025 :
    historyCheck 7 ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩
    [] h10_parent_cover_025
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_026 :
    historyCheck 7 ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩
    [] h10_parent_cover_026
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_027 :
    historyCheck 8 ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩
    [⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩, ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩, ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩, ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩, ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩, ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩, ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩, ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩, ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩, ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩, ⟨[12, 9, 12, 1, 13, 5, 5], some 10⟩, ⟨[12, 9, 12, 1, 13, 14, 14], some 10⟩, ⟨[12, 9, 12, 10, 13, 5, 14], some 10⟩] h10_parent_cover_027
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_000
  · exact h10_negative_001
  · exact h10_negative_004
  · exact h10_negative_006
  · exact h10_negative_007
  · exact h10_negative_010
  · exact h10_negative_013
  · exact h10_negative_015
  · exact h10_negative_017
  · exact h10_negative_018
  · exact h10_negative_021
  · exact h10_negative_024
  · exact h10_negative_025
  · exact h10_negative_026

private theorem h10_negative_028 :
    historyCheck 9 ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩
    [⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩] h10_parent_cover_028
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_027

private theorem h10_negative_029 :
    historyCheck 10 ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩
    [⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩] h10_parent_cover_029
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_028

private theorem h10_negative_030 :
    historyCheck 6 ⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩
    [] h10_parent_cover_030
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_031 :
    historyCheck 7 ⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩
    [⟨[6, 0, 11, 0, 2, 2, 12], some 14⟩] h10_parent_cover_031
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_030

private theorem h10_negative_032 :
    historyCheck 7 ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩
    [] h10_parent_cover_032
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_033 :
    historyCheck 7 ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩
    [] h10_parent_cover_033
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_034 :
    historyCheck 7 ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩
    [] h10_parent_cover_034
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_035 :
    historyCheck 7 ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩
    [] h10_parent_cover_035
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_036 :
    historyCheck 6 ⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩
    [] h10_parent_cover_036
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_037 :
    historyCheck 7 ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩
    [⟨[6, 0, 11, 4, 16, 16, 16], some 14⟩] h10_parent_cover_037
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_036

private theorem h10_negative_038 :
    historyCheck 7 ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩
    [] h10_parent_cover_038
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_039 :
    historyCheck 7 ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩
    [] h10_parent_cover_039
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_040 :
    historyCheck 6 ⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩
    [] h10_parent_cover_040
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_041 :
    historyCheck 7 ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩
    [⟨[6, 0, 15, 14, 11, 16, 16], some 14⟩] h10_parent_cover_041
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_040

private theorem h10_negative_042 :
    historyCheck 6 ⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩
    [] h10_parent_cover_042
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_043 :
    historyCheck 7 ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩
    [⟨[6, 0, 15, 14, 16, 6, 12], some 14⟩] h10_parent_cover_043
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_042

private theorem h10_negative_044 :
    historyCheck 7 ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩
    [] h10_parent_cover_044
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_045 :
    historyCheck 7 ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩
    [] h10_parent_cover_045
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_046 :
    historyCheck 4 ⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩
    [] h10_parent_cover_046
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_047 :
    historyCheck 4 ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩
    [] h10_parent_cover_047
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_048 :
    historyCheck 3 ⟨[6, 4, 10, 9, 3, 14, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 9, 3, 14, 13], none⟩
    [] h10_parent_cover_048
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_049 :
    historyCheck 4 ⟨[12, 9, 0, 9, 8, 9, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 9, 8, 9, 8], none⟩
    [⟨[6, 4, 10, 9, 3, 14, 13], none⟩] h10_parent_cover_049
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_048

private theorem h10_negative_050 :
    historyCheck 3 ⟨[6, 4, 10, 4, 4, 9, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 4, 4, 9, 4], none⟩
    [] h10_parent_cover_050
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_051 :
    historyCheck 4 ⟨[12, 9, 0, 9, 8, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 9, 8, 18, 8], none⟩
    [⟨[6, 4, 10, 4, 4, 9, 4], none⟩] h10_parent_cover_051
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_050

private theorem h10_negative_052 :
    historyCheck 4 ⟨[12, 9, 0, 9, 8, 18, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 9, 8, 18, 17], none⟩
    [] h10_parent_cover_052
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_053 :
    historyCheck 2 ⟨[3, 2, 5, 4, 7, 2, 2], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 4, 7, 2, 2], none⟩
    [] h10_parent_cover_053
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_054 :
    historyCheck 3 ⟨[6, 4, 10, 8, 14, 4, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 8, 14, 4, 4], none⟩
    [⟨[3, 2, 5, 4, 7, 2, 2], none⟩] h10_parent_cover_054
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_053

private theorem h10_negative_055 :
    historyCheck 4 ⟨[12, 9, 0, 18, 8, 9, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 18, 8, 9, 8], none⟩
    [⟨[6, 4, 10, 8, 14, 4, 4], none⟩] h10_parent_cover_055
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_054

private theorem h10_negative_056 :
    historyCheck 4 ⟨[12, 9, 0, 18, 8, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 18, 8, 18, 8], none⟩
    [] h10_parent_cover_056
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_057 :
    historyCheck 1 ⟨[1, 11, 2, 2, 3, 12, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 2, 2, 3, 12, 4], none⟩
    [] h10_parent_cover_057
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_058 :
    historyCheck 2 ⟨[3, 2, 5, 4, 7, 4, 9], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 4, 7, 4, 9], none⟩
    [⟨[1, 11, 2, 2, 3, 12, 4], none⟩] h10_parent_cover_058
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_057

private theorem h10_negative_059 :
    historyCheck 3 ⟨[6, 4, 10, 8, 14, 8, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 8, 14, 8, 18], none⟩
    [⟨[3, 2, 5, 4, 7, 4, 9], none⟩] h10_parent_cover_059
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_058

private theorem h10_negative_060 :
    historyCheck 4 ⟨[12, 9, 0, 18, 8, 18, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 18, 8, 18, 17], none⟩
    [⟨[6, 4, 10, 8, 14, 8, 18], none⟩] h10_parent_cover_060
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_059

private theorem h10_negative_061 :
    historyCheck 3 ⟨[6, 4, 10, 8, 18, 18, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 8, 18, 18, 13], none⟩
    [] h10_parent_cover_061
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_062 :
    historyCheck 4 ⟨[12, 9, 0, 18, 17, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 18, 17, 18, 8], none⟩
    [⟨[6, 4, 10, 8, 18, 18, 13], none⟩] h10_parent_cover_062
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_061

private theorem h10_negative_063 :
    historyCheck 4 ⟨[12, 9, 0, 18, 17, 18, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 18, 17, 18, 17], none⟩
    [] h10_parent_cover_063
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_064 :
    historyCheck 5 ⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩
    [⟨[1, 11, 4, 9, 18, 18, 8], some 8⟩, ⟨[1, 11, 4, 14, 18, 8, 8], some 18⟩, ⟨[12, 9, 0, 9, 8, 9, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 8], none⟩, ⟨[12, 9, 0, 9, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 8, 9, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 8], none⟩, ⟨[12, 9, 0, 18, 8, 18, 17], none⟩, ⟨[12, 9, 0, 18, 17, 18, 8], none⟩, ⟨[12, 9, 0, 18, 17, 18, 17], none⟩] h10_parent_cover_064
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_046
  · exact h10_negative_047
  · exact h10_negative_049
  · exact h10_negative_051
  · exact h10_negative_052
  · exact h10_negative_055
  · exact h10_negative_056
  · exact h10_negative_060
  · exact h10_negative_062
  · exact h10_negative_063

private theorem h10_negative_065 :
    historyCheck 6 ⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩
    [⟨[3, 2, 10, 9, 17, 17, 17], some 16⟩] h10_parent_cover_065
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_064

private theorem h10_negative_066 :
    historyCheck 7 ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩
    [⟨[6, 5, 1, 0, 16, 16, 16], some 14⟩] h10_parent_cover_066
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_065

private theorem h10_negative_067 :
    historyCheck 6 ⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩
    [] h10_parent_cover_067
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_068 :
    historyCheck 7 ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩
    [⟨[6, 5, 1, 5, 6, 12, 16], some 14⟩] h10_parent_cover_068
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_067

private theorem h10_negative_069 :
    historyCheck 7 ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩
    [] h10_parent_cover_069
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_070 :
    historyCheck 5 ⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩
    [] h10_parent_cover_070
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_071 :
    historyCheck 6 ⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩
    [⟨[3, 2, 12, 14, 15, 7, 18], some 6⟩] h10_parent_cover_071
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_070

private theorem h10_negative_072 :
    historyCheck 7 ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩
    [⟨[6, 5, 5, 10, 11, 16, 16], some 14⟩] h10_parent_cover_072
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_071

private theorem h10_negative_073 :
    historyCheck 4 ⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩
    [] h10_parent_cover_073
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_074 :
    historyCheck 5 ⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩
    [⟨[1, 11, 5, 17, 8, 6, 7], some 18⟩] h10_parent_cover_074
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_073

private theorem h10_negative_075 :
    historyCheck 6 ⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩
    [⟨[3, 2, 12, 14, 17, 12, 15], some 16⟩] h10_parent_cover_075
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_074

private theorem h10_negative_076 :
    historyCheck 7 ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩
    [⟨[6, 5, 5, 10, 16, 6, 12], some 14⟩] h10_parent_cover_076
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_075

private theorem h10_negative_077 :
    historyCheck 6 ⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩
    [] h10_parent_cover_077
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_078 :
    historyCheck 7 ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩
    [⟨[6, 5, 5, 15, 1, 12, 16], some 14⟩] h10_parent_cover_078
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_077

private theorem h10_negative_079 :
    historyCheck 6 ⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩
    [] h10_parent_cover_079
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_080 :
    historyCheck 7 ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩
    [⟨[6, 5, 5, 15, 6, 2, 12], some 14⟩] h10_parent_cover_080
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_079

private theorem h10_negative_081 :
    historyCheck 7 ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩
    [] h10_parent_cover_081
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_082 :
    historyCheck 8 ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩
    [⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩, ⟨[12, 1, 2, 1, 4, 14, 14], some 10⟩, ⟨[12, 1, 2, 1, 13, 14, 5], some 10⟩, ⟨[12, 1, 2, 10, 4, 5, 14], some 10⟩, ⟨[12, 1, 2, 10, 13, 5, 5], some 10⟩, ⟨[12, 1, 2, 10, 13, 14, 14], some 10⟩, ⟨[12, 1, 11, 1, 4, 14, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 5, 5], some 10⟩, ⟨[12, 1, 11, 10, 4, 14, 14], some 10⟩, ⟨[12, 1, 11, 10, 13, 14, 5], some 10⟩, ⟨[12, 10, 2, 1, 4, 5, 14], some 10⟩, ⟨[12, 10, 2, 1, 13, 5, 5], some 10⟩, ⟨[12, 10, 2, 1, 13, 14, 14], some 10⟩, ⟨[12, 10, 2, 10, 13, 5, 14], some 10⟩, ⟨[12, 10, 11, 1, 4, 5, 5], some 10⟩, ⟨[12, 10, 11, 1, 4, 14, 14], some 10⟩, ⟨[12, 10, 11, 1, 13, 14, 5], some 10⟩, ⟨[12, 10, 11, 10, 4, 5, 14], some 10⟩, ⟨[12, 10, 11, 10, 13, 5, 5], some 10⟩, ⟨[12, 10, 11, 10, 13, 14, 14], some 10⟩] h10_parent_cover_082
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_031
  · exact h10_negative_032
  · exact h10_negative_033
  · exact h10_negative_034
  · exact h10_negative_035
  · exact h10_negative_037
  · exact h10_negative_038
  · exact h10_negative_039
  · exact h10_negative_041
  · exact h10_negative_043
  · exact h10_negative_044
  · exact h10_negative_045
  · exact h10_negative_066
  · exact h10_negative_068
  · exact h10_negative_069
  · exact h10_negative_072
  · exact h10_negative_076
  · exact h10_negative_078
  · exact h10_negative_080
  · exact h10_negative_081

private theorem h10_negative_083 :
    historyCheck 9 ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩
    [⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩] h10_parent_cover_083
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_082

private theorem h10_negative_084 :
    historyCheck 10 ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩
    [⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩] h10_parent_cover_084
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_083

private theorem h10_negative_085 :
    historyCheck 4 ⟨[1, 10, 7, 0, 18, 0, 18], some 2⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 10, 7, 0, 18, 0, 18], some 2⟩
    [] h10_parent_cover_085
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_086 :
    historyCheck 5 ⟨[3, 0, 15, 1, 16, 2, 16], some 6⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 15, 1, 16, 2, 16], some 6⟩
    [⟨[1, 10, 7, 0, 18, 0, 18], some 2⟩] h10_parent_cover_086
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_085

private theorem h10_negative_087 :
    historyCheck 6 ⟨[6, 1, 10, 4, 12, 6, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 1, 10, 4, 12, 6, 12], some 14⟩
    [⟨[3, 0, 15, 1, 16, 2, 16], some 6⟩] h10_parent_cover_087
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_086

private theorem h10_negative_088 :
    historyCheck 7 ⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩
    [⟨[6, 1, 10, 4, 12, 6, 12], some 14⟩] h10_parent_cover_088
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_087

private theorem h10_negative_089 :
    historyCheck 6 ⟨[6, 6, 0, 0, 12, 6, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 6, 0, 0, 12, 6, 12], some 14⟩
    [] h10_parent_cover_089
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_090 :
    historyCheck 7 ⟨[12, 12, 0, 1, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 12, 0, 1, 4, 14, 5], some 10⟩
    [⟨[6, 6, 0, 0, 12, 6, 12], some 14⟩] h10_parent_cover_090
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_089

private theorem h10_negative_091 :
    historyCheck 5 ⟨[3, 3, 0, 2, 11, 0, 16], some 6⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 3, 0, 2, 11, 0, 16], some 6⟩
    [] h10_parent_cover_091
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_092 :
    historyCheck 6 ⟨[6, 6, 0, 5, 2, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 6, 0, 5, 2, 2, 12], some 14⟩
    [⟨[3, 3, 0, 2, 11, 0, 16], some 6⟩] h10_parent_cover_092
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_091

private theorem h10_negative_093 :
    historyCheck 7 ⟨[12, 12, 0, 10, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 12, 0, 10, 4, 5, 5], some 10⟩
    [⟨[6, 6, 0, 5, 2, 2, 12], some 14⟩] h10_parent_cover_093
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_092

private theorem h10_negative_094 :
    historyCheck 7 ⟨[12, 12, 0, 10, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 12, 0, 10, 4, 14, 14], some 10⟩
    [] h10_parent_cover_094
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_095 :
    historyCheck 7 ⟨[12, 12, 0, 10, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 12, 0, 10, 13, 14, 5], some 10⟩
    [] h10_parent_cover_095
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_096 :
    historyCheck 7 ⟨[12, 12, 9, 10, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 12, 9, 10, 4, 14, 5], some 10⟩
    [] h10_parent_cover_096
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_097 :
    historyCheck 8 ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩
    [⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩, ⟨[12, 12, 0, 1, 4, 14, 5], some 10⟩, ⟨[12, 12, 0, 10, 4, 5, 5], some 10⟩, ⟨[12, 12, 0, 10, 4, 14, 14], some 10⟩, ⟨[12, 12, 0, 10, 13, 14, 5], some 10⟩, ⟨[12, 12, 9, 10, 4, 14, 5], some 10⟩] h10_parent_cover_097
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_088
  · exact h10_negative_090
  · exact h10_negative_093
  · exact h10_negative_094
  · exact h10_negative_095
  · exact h10_negative_096

private theorem h10_negative_098 :
    historyCheck 9 ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩
    [⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩] h10_parent_cover_098
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_097

private theorem h10_negative_099 :
    historyCheck 10 ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩
    [⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩] h10_parent_cover_099
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_098

private theorem h10_negative_100 :
    historyCheck 7 ⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩
    [] h10_parent_cover_100
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_101 :
    historyCheck 7 ⟨[13, 0, 2, 1, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 2, 1, 13, 5, 5], some 10⟩
    [] h10_parent_cover_101
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_102 :
    historyCheck 5 ⟨[3, 5, 0, 5, 8, 3, 8], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 5, 0, 5, 8, 3, 8], some 12⟩
    [] h10_parent_cover_102
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_103 :
    historyCheck 6 ⟨[6, 10, 0, 10, 16, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 0, 10, 16, 6, 17], some 4⟩
    [⟨[3, 5, 0, 5, 8, 3, 8], some 12⟩] h10_parent_cover_103
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_102

private theorem h10_negative_104 :
    historyCheck 7 ⟨[13, 0, 2, 1, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 2, 1, 13, 14, 14], some 10⟩
    [⟨[6, 10, 0, 10, 16, 6, 17], some 4⟩] h10_parent_cover_104
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_103

private theorem h10_negative_105 :
    historyCheck 6 ⟨[6, 10, 0, 15, 6, 2, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 0, 15, 6, 2, 17], some 4⟩
    [] h10_parent_cover_105
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_106 :
    historyCheck 7 ⟨[13, 0, 2, 10, 13, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 2, 10, 13, 5, 14], some 10⟩
    [⟨[6, 10, 0, 15, 6, 2, 17], some 4⟩] h10_parent_cover_106
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_105

private theorem h10_negative_107 :
    historyCheck 7 ⟨[13, 0, 11, 1, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 11, 1, 4, 5, 5], some 10⟩
    [] h10_parent_cover_107
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_108 :
    historyCheck 3 ⟨[6, 1, 0, 4, 17, 13, 0], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 1, 0, 4, 17, 13, 0], none⟩
    [] h10_parent_cover_108
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_109 :
    historyCheck 4 ⟨[12, 2, 0, 9, 15, 7, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 2, 0, 9, 15, 7, 1], none⟩
    [⟨[6, 1, 0, 4, 17, 13, 0], none⟩] h10_parent_cover_109
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_108

private theorem h10_negative_110 :
    historyCheck 4 ⟨[12, 2, 0, 9, 15, 7, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 2, 0, 9, 15, 7, 10], none⟩
    [] h10_parent_cover_110
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_111 :
    historyCheck 4 ⟨[12, 2, 0, 9, 15, 16, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 2, 0, 9, 15, 16, 1], none⟩
    [] h10_parent_cover_111
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_112 :
    historyCheck 3 ⟨[6, 1, 0, 4, 17, 17, 14], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 1, 0, 4, 17, 17, 14], none⟩
    [] h10_parent_cover_112
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_113 :
    historyCheck 4 ⟨[12, 2, 0, 9, 15, 16, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 2, 0, 9, 15, 16, 10], none⟩
    [⟨[6, 1, 0, 4, 17, 17, 14], none⟩] h10_parent_cover_113
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_112

private theorem h10_negative_114 :
    historyCheck 1 ⟨[1, 11, 7, 2, 1, 15, 16], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 7, 2, 1, 15, 16], none⟩
    [] h10_parent_cover_114
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_115 :
    historyCheck 2 ⟨[3, 2, 15, 4, 3, 11, 14], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 15, 4, 3, 11, 14], none⟩
    [⟨[1, 11, 7, 2, 1, 15, 16], none⟩] h10_parent_cover_115
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_114

private theorem h10_negative_116 :
    historyCheck 3 ⟨[6, 5, 10, 9, 7, 3, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 5, 10, 9, 7, 3, 10], none⟩
    [⟨[3, 2, 15, 4, 3, 11, 14], none⟩] h10_parent_cover_116
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_115

private theorem h10_negative_117 :
    historyCheck 4 ⟨[12, 11, 0, 9, 15, 7, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 11, 0, 9, 15, 7, 1], none⟩
    [⟨[6, 5, 10, 9, 7, 3, 10], none⟩] h10_parent_cover_117
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_116

private theorem h10_negative_118 :
    historyCheck 3 ⟨[6, 5, 10, 4, 7, 13, 14], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 5, 10, 4, 7, 13, 14], none⟩
    [] h10_parent_cover_118
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_119 :
    historyCheck 4 ⟨[12, 11, 0, 9, 15, 7, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 11, 0, 9, 15, 7, 10], none⟩
    [⟨[6, 5, 10, 4, 7, 13, 14], none⟩] h10_parent_cover_119
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_118

private theorem h10_negative_120 :
    historyCheck 2 ⟨[3, 2, 15, 1, 13, 18, 9], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 15, 1, 13, 18, 9], none⟩
    [] h10_parent_cover_120
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_121 :
    historyCheck 3 ⟨[6, 5, 10, 4, 7, 18, 0], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 5, 10, 4, 7, 18, 0], none⟩
    [⟨[3, 2, 15, 1, 13, 18, 9], none⟩] h10_parent_cover_121
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_120

private theorem h10_negative_122 :
    historyCheck 4 ⟨[12, 11, 0, 9, 15, 16, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 11, 0, 9, 15, 16, 1], none⟩
    [⟨[6, 5, 10, 4, 7, 18, 0], none⟩] h10_parent_cover_122
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_121

private theorem h10_negative_123 :
    historyCheck 2 ⟨[3, 2, 15, 4, 3, 14, 2], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 15, 4, 3, 14, 2], none⟩
    [] h10_parent_cover_123
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_124 :
    historyCheck 3 ⟨[6, 5, 10, 9, 7, 8, 5], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 5, 10, 9, 7, 8, 5], none⟩
    [⟨[3, 2, 15, 4, 3, 14, 2], none⟩] h10_parent_cover_124
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_123

private theorem h10_negative_125 :
    historyCheck 4 ⟨[12, 11, 0, 9, 15, 16, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 11, 0, 9, 15, 16, 10], none⟩
    [⟨[6, 5, 10, 9, 7, 8, 5], none⟩] h10_parent_cover_125
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_124

private theorem h10_negative_126 :
    historyCheck 5 ⟨[3, 5, 2, 10, 5, 13, 8], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 5, 2, 10, 5, 13, 8], some 2⟩
    [⟨[12, 2, 0, 9, 15, 7, 1], none⟩, ⟨[12, 2, 0, 9, 15, 7, 10], none⟩, ⟨[12, 2, 0, 9, 15, 16, 1], none⟩, ⟨[12, 2, 0, 9, 15, 16, 10], none⟩, ⟨[12, 11, 0, 9, 15, 7, 1], none⟩, ⟨[12, 11, 0, 9, 15, 7, 10], none⟩, ⟨[12, 11, 0, 9, 15, 16, 1], none⟩, ⟨[12, 11, 0, 9, 15, 16, 10], none⟩] h10_parent_cover_126
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_109
  · exact h10_negative_110
  · exact h10_negative_111
  · exact h10_negative_113
  · exact h10_negative_117
  · exact h10_negative_119
  · exact h10_negative_122
  · exact h10_negative_125

private theorem h10_negative_127 :
    historyCheck 6 ⟨[6, 10, 5, 0, 12, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 5, 0, 12, 6, 17], some 4⟩
    [⟨[3, 5, 2, 10, 5, 13, 8], some 2⟩] h10_parent_cover_127
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_126

private theorem h10_negative_128 :
    historyCheck 7 ⟨[13, 0, 11, 1, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 11, 1, 4, 14, 14], some 10⟩
    [⟨[6, 10, 5, 0, 12, 6, 17], some 4⟩] h10_parent_cover_128
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_127

private theorem h10_negative_129 :
    historyCheck 5 ⟨[3, 5, 2, 10, 7, 18, 5], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 5, 2, 10, 7, 18, 5], some 12⟩
    [] h10_parent_cover_129
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_130 :
    historyCheck 6 ⟨[6, 10, 5, 0, 16, 16, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 5, 0, 16, 16, 12], some 4⟩
    [⟨[3, 5, 2, 10, 7, 18, 5], some 12⟩] h10_parent_cover_130
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_129

private theorem h10_negative_131 :
    historyCheck 7 ⟨[13, 0, 11, 1, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 11, 1, 13, 14, 5], some 10⟩
    [⟨[6, 10, 5, 0, 16, 16, 12], some 4⟩] h10_parent_cover_131
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_130

private theorem h10_negative_132 :
    historyCheck 6 ⟨[6, 10, 5, 5, 2, 2, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 5, 5, 2, 2, 17], some 4⟩
    [] h10_parent_cover_132
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_133 :
    historyCheck 7 ⟨[13, 0, 11, 10, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 11, 10, 4, 5, 14], some 10⟩
    [⟨[6, 10, 5, 5, 2, 2, 17], some 4⟩] h10_parent_cover_133
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_132

private theorem h10_negative_134 :
    historyCheck 6 ⟨[6, 10, 5, 5, 6, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 5, 5, 6, 12, 12], some 4⟩
    [] h10_parent_cover_134
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_135 :
    historyCheck 7 ⟨[13, 0, 11, 10, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 11, 10, 13, 5, 5], some 10⟩
    [⟨[6, 10, 5, 5, 6, 12, 12], some 4⟩] h10_parent_cover_135
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_134

private theorem h10_negative_136 :
    historyCheck 7 ⟨[13, 0, 11, 10, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 0, 11, 10, 13, 14, 14], some 10⟩
    [] h10_parent_cover_136
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_137 :
    historyCheck 5 ⟨[3, 4, 17, 14, 10, 5, 18], some 6⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 4, 17, 14, 10, 5, 18], some 6⟩
    [] h10_parent_cover_137
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_138 :
    historyCheck 6 ⟨[6, 9, 15, 10, 1, 12, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 9, 15, 10, 1, 12, 16], some 14⟩
    [⟨[3, 4, 17, 14, 10, 5, 18], some 6⟩] h10_parent_cover_138
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_137

private theorem h10_negative_139 :
    historyCheck 5 ⟨[3, 7, 7, 10, 0, 11, 8], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 7, 7, 10, 0, 11, 8], some 2⟩
    [] h10_parent_cover_139
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_140 :
    historyCheck 6 ⟨[6, 14, 15, 0, 2, 2, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 14, 15, 0, 2, 2, 17], some 4⟩
    [⟨[3, 7, 7, 10, 0, 11, 8], some 2⟩] h10_parent_cover_140
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_139

private theorem h10_negative_141 :
    historyCheck 7 ⟨[13, 9, 11, 1, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 9, 11, 1, 4, 5, 14], some 10⟩
    [⟨[6, 9, 15, 10, 1, 12, 16], some 14⟩, ⟨[6, 14, 15, 0, 2, 2, 17], some 4⟩] h10_parent_cover_141
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h10_negative_138
  · exact h10_negative_140

private theorem h10_negative_142 :
    historyCheck 4 ⟨[1, 12, 8, 7, 6, 5, 7], some 18⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 12, 8, 7, 6, 5, 7], some 18⟩
    [] h10_parent_cover_142
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_143 :
    historyCheck 5 ⟨[3, 4, 17, 14, 12, 10, 15], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 4, 17, 14, 12, 10, 15], some 16⟩
    [⟨[1, 12, 8, 7, 6, 5, 7], some 18⟩] h10_parent_cover_143
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_142

private theorem h10_negative_144 :
    historyCheck 6 ⟨[6, 9, 15, 10, 6, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 9, 15, 10, 6, 2, 12], some 14⟩
    [⟨[3, 4, 17, 14, 12, 10, 15], some 16⟩] h10_parent_cover_144
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_143

private theorem h10_negative_145 :
    historyCheck 5 ⟨[3, 7, 7, 10, 2, 16, 5], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 7, 7, 10, 2, 16, 5], some 12⟩
    [] h10_parent_cover_145
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_146 :
    historyCheck 6 ⟨[6, 14, 15, 0, 6, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 14, 15, 0, 6, 12, 12], some 4⟩
    [⟨[3, 7, 7, 10, 2, 16, 5], some 12⟩] h10_parent_cover_146
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_145

private theorem h10_negative_147 :
    historyCheck 7 ⟨[13, 9, 11, 1, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 9, 11, 1, 13, 5, 5], some 10⟩
    [⟨[6, 9, 15, 10, 6, 2, 12], some 14⟩, ⟨[6, 14, 15, 0, 6, 12, 12], some 4⟩] h10_parent_cover_147
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h10_negative_144
  · exact h10_negative_146

private theorem h10_negative_148 :
    historyCheck 7 ⟨[13, 9, 11, 1, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 9, 11, 1, 13, 14, 14], some 10⟩
    [] h10_parent_cover_148
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_149 :
    historyCheck 7 ⟨[13, 9, 11, 10, 13, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 9, 11, 10, 13, 5, 14], some 10⟩
    [] h10_parent_cover_149
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_150 :
    historyCheck 8 ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩
    [⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩, ⟨[13, 0, 2, 1, 13, 5, 5], some 10⟩, ⟨[13, 0, 2, 1, 13, 14, 14], some 10⟩, ⟨[13, 0, 2, 10, 13, 5, 14], some 10⟩, ⟨[13, 0, 11, 1, 4, 5, 5], some 10⟩, ⟨[13, 0, 11, 1, 4, 14, 14], some 10⟩, ⟨[13, 0, 11, 1, 13, 14, 5], some 10⟩, ⟨[13, 0, 11, 10, 4, 5, 14], some 10⟩, ⟨[13, 0, 11, 10, 13, 5, 5], some 10⟩, ⟨[13, 0, 11, 10, 13, 14, 14], some 10⟩, ⟨[13, 9, 11, 1, 4, 5, 14], some 10⟩, ⟨[13, 9, 11, 1, 13, 5, 5], some 10⟩, ⟨[13, 9, 11, 1, 13, 14, 14], some 10⟩, ⟨[13, 9, 11, 10, 13, 5, 14], some 10⟩] h10_parent_cover_150
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_100
  · exact h10_negative_101
  · exact h10_negative_104
  · exact h10_negative_106
  · exact h10_negative_107
  · exact h10_negative_128
  · exact h10_negative_131
  · exact h10_negative_133
  · exact h10_negative_135
  · exact h10_negative_136
  · exact h10_negative_141
  · exact h10_negative_147
  · exact h10_negative_148
  · exact h10_negative_149

private theorem h10_negative_151 :
    historyCheck 9 ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩
    [⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩] h10_parent_cover_151
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_150

private theorem h10_negative_152 :
    historyCheck 10 ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩
    [⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩] h10_parent_cover_152
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_151

private theorem h10_negative_153 :
    historyCheck 5 ⟨[3, 0, 0, 10, 10, 10, 15], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 0, 10, 10, 10, 15], some 16⟩
    [] h10_parent_cover_153
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_154 :
    historyCheck 6 ⟨[6, 0, 1, 1, 2, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 1, 1, 2, 2, 12], some 14⟩
    [⟨[3, 0, 0, 10, 10, 10, 15], some 16⟩] h10_parent_cover_154
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_153

private theorem h10_negative_155 :
    historyCheck 7 ⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩
    [⟨[6, 0, 1, 1, 2, 2, 12], some 14⟩] h10_parent_cover_155
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_154

private theorem h10_negative_156 :
    historyCheck 7 ⟨[12, 0, 2, 2, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 2, 2, 4, 14, 14], some 10⟩
    [] h10_parent_cover_156
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_157 :
    historyCheck 7 ⟨[12, 0, 2, 2, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 2, 2, 13, 14, 5], some 10⟩
    [] h10_parent_cover_157
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_158 :
    historyCheck 7 ⟨[12, 0, 2, 11, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 2, 11, 4, 5, 14], some 10⟩
    [] h10_parent_cover_158
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_159 :
    historyCheck 7 ⟨[12, 0, 2, 11, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 2, 11, 13, 5, 5], some 10⟩
    [] h10_parent_cover_159
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_160 :
    historyCheck 5 ⟨[3, 0, 0, 12, 17, 17, 17], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 0, 12, 17, 17, 17], some 16⟩
    [] h10_parent_cover_160
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_161 :
    historyCheck 6 ⟨[6, 0, 1, 5, 16, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 1, 5, 16, 16, 16], some 14⟩
    [⟨[3, 0, 0, 12, 17, 17, 17], some 16⟩] h10_parent_cover_161
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_160

private theorem h10_negative_162 :
    historyCheck 7 ⟨[12, 0, 2, 11, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 2, 11, 13, 14, 14], some 10⟩
    [⟨[6, 0, 1, 5, 16, 16, 16], some 14⟩] h10_parent_cover_162
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_161

private theorem h10_negative_163 :
    historyCheck 7 ⟨[12, 0, 11, 2, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 11, 2, 4, 14, 5], some 10⟩
    [] h10_parent_cover_163
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_164 :
    historyCheck 7 ⟨[12, 0, 11, 11, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 11, 11, 4, 5, 5], some 10⟩
    [] h10_parent_cover_164
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_165 :
    historyCheck 5 ⟨[3, 0, 2, 17, 15, 7, 18], some 6⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 2, 17, 15, 7, 18], some 6⟩
    [] h10_parent_cover_165
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_166 :
    historyCheck 6 ⟨[6, 0, 5, 15, 11, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 5, 15, 11, 16, 16], some 14⟩
    [⟨[3, 0, 2, 17, 15, 7, 18], some 6⟩] h10_parent_cover_166
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_165

private theorem h10_negative_167 :
    historyCheck 7 ⟨[12, 0, 11, 11, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 11, 11, 4, 14, 14], some 10⟩
    [⟨[6, 0, 5, 15, 11, 16, 16], some 14⟩] h10_parent_cover_167
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_166

private theorem h10_negative_168 :
    historyCheck 5 ⟨[3, 0, 2, 17, 17, 12, 15], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 2, 17, 17, 12, 15], some 16⟩
    [] h10_parent_cover_168
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_169 :
    historyCheck 6 ⟨[6, 0, 5, 15, 16, 6, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 5, 15, 16, 6, 12], some 14⟩
    [⟨[3, 0, 2, 17, 17, 12, 15], some 16⟩] h10_parent_cover_169
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_168

private theorem h10_negative_170 :
    historyCheck 7 ⟨[12, 0, 11, 11, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 0, 11, 11, 13, 14, 5], some 10⟩
    [⟨[6, 0, 5, 15, 16, 6, 12], some 14⟩] h10_parent_cover_170
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_169

private theorem h10_negative_171 :
    historyCheck 7 ⟨[12, 9, 11, 2, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 11, 2, 4, 5, 5], some 10⟩
    [] h10_parent_cover_171
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_172 :
    historyCheck 6 ⟨[6, 4, 15, 10, 11, 16, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 4, 15, 10, 11, 16, 16], some 14⟩
    [] h10_parent_cover_172
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_173 :
    historyCheck 7 ⟨[12, 9, 11, 2, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 11, 2, 4, 14, 14], some 10⟩
    [⟨[6, 4, 15, 10, 11, 16, 16], some 14⟩] h10_parent_cover_173
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_172

private theorem h10_negative_174 :
    historyCheck 6 ⟨[6, 4, 15, 10, 16, 6, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 4, 15, 10, 16, 6, 12], some 14⟩
    [] h10_parent_cover_174
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_175 :
    historyCheck 7 ⟨[12, 9, 11, 2, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 11, 2, 13, 14, 5], some 10⟩
    [⟨[6, 4, 15, 10, 16, 6, 12], some 14⟩] h10_parent_cover_175
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_174

private theorem h10_negative_176 :
    historyCheck 5 ⟨[3, 2, 7, 17, 10, 5, 18], some 6⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 7, 17, 10, 5, 18], some 6⟩
    [] h10_parent_cover_176
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_177 :
    historyCheck 6 ⟨[6, 4, 15, 15, 1, 12, 16], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 4, 15, 15, 1, 12, 16], some 14⟩
    [⟨[3, 2, 7, 17, 10, 5, 18], some 6⟩] h10_parent_cover_177
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_176

private theorem h10_negative_178 :
    historyCheck 7 ⟨[12, 9, 11, 11, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 11, 11, 4, 5, 14], some 10⟩
    [⟨[6, 4, 15, 15, 1, 12, 16], some 14⟩] h10_parent_cover_178
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_177

private theorem h10_negative_179 :
    historyCheck 5 ⟨[3, 2, 7, 17, 12, 10, 15], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 7, 17, 12, 10, 15], some 16⟩
    [] h10_parent_cover_179
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_180 :
    historyCheck 6 ⟨[6, 4, 15, 15, 6, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 4, 15, 15, 6, 2, 12], some 14⟩
    [⟨[3, 2, 7, 17, 12, 10, 15], some 16⟩] h10_parent_cover_180
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_179

private theorem h10_negative_181 :
    historyCheck 7 ⟨[12, 9, 11, 11, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 11, 11, 13, 5, 5], some 10⟩
    [⟨[6, 4, 15, 15, 6, 2, 12], some 14⟩] h10_parent_cover_181
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_180

private theorem h10_negative_182 :
    historyCheck 7 ⟨[12, 9, 11, 11, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 9, 11, 11, 13, 14, 14], some 10⟩
    [] h10_parent_cover_182
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_183 :
    historyCheck 8 ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩
    [⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩, ⟨[12, 0, 2, 2, 4, 14, 14], some 10⟩, ⟨[12, 0, 2, 2, 13, 14, 5], some 10⟩, ⟨[12, 0, 2, 11, 4, 5, 14], some 10⟩, ⟨[12, 0, 2, 11, 13, 5, 5], some 10⟩, ⟨[12, 0, 2, 11, 13, 14, 14], some 10⟩, ⟨[12, 0, 11, 2, 4, 14, 5], some 10⟩, ⟨[12, 0, 11, 11, 4, 5, 5], some 10⟩, ⟨[12, 0, 11, 11, 4, 14, 14], some 10⟩, ⟨[12, 0, 11, 11, 13, 14, 5], some 10⟩, ⟨[12, 9, 11, 2, 4, 5, 5], some 10⟩, ⟨[12, 9, 11, 2, 4, 14, 14], some 10⟩, ⟨[12, 9, 11, 2, 13, 14, 5], some 10⟩, ⟨[12, 9, 11, 11, 4, 5, 14], some 10⟩, ⟨[12, 9, 11, 11, 13, 5, 5], some 10⟩, ⟨[12, 9, 11, 11, 13, 14, 14], some 10⟩] h10_parent_cover_183
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_155
  · exact h10_negative_156
  · exact h10_negative_157
  · exact h10_negative_158
  · exact h10_negative_159
  · exact h10_negative_162
  · exact h10_negative_163
  · exact h10_negative_164
  · exact h10_negative_167
  · exact h10_negative_170
  · exact h10_negative_171
  · exact h10_negative_173
  · exact h10_negative_175
  · exact h10_negative_178
  · exact h10_negative_181
  · exact h10_negative_182

private theorem h10_negative_184 :
    historyCheck 9 ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩
    [⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩] h10_parent_cover_184
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_183

private theorem h10_negative_185 :
    historyCheck 10 ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩
    [⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩] h10_parent_cover_185
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_184

private theorem h10_negative_186 :
    historyCheck 5 ⟨[3, 0, 5, 5, 5, 18, 5], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 0, 5, 5, 5, 18, 5], some 12⟩
    [] h10_parent_cover_186
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_187 :
    historyCheck 6 ⟨[6, 0, 10, 10, 11, 16, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 10, 10, 11, 16, 12], some 4⟩
    [⟨[3, 0, 5, 5, 5, 18, 5], some 12⟩] h10_parent_cover_187
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_186

private theorem h10_negative_188 :
    historyCheck 7 ⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩
    [⟨[6, 0, 10, 10, 11, 16, 12], some 4⟩] h10_parent_cover_188
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_187

private theorem h10_negative_189 :
    historyCheck 6 ⟨[6, 0, 10, 15, 1, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 0, 10, 15, 1, 12, 12], some 4⟩
    [] h10_parent_cover_189
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_190 :
    historyCheck 7 ⟨[12, 1, 1, 11, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 1, 11, 4, 5, 5], some 10⟩
    [⟨[6, 0, 10, 15, 1, 12, 12], some 4⟩] h10_parent_cover_190
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_189

private theorem h10_negative_191 :
    historyCheck 7 ⟨[12, 1, 1, 11, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 1, 11, 4, 14, 14], some 10⟩
    [] h10_parent_cover_191
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_192 :
    historyCheck 7 ⟨[12, 1, 1, 11, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 1, 11, 13, 14, 5], some 10⟩
    [] h10_parent_cover_192
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_193 :
    historyCheck 7 ⟨[12, 1, 10, 11, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 1, 10, 11, 4, 14, 5], some 10⟩
    [] h10_parent_cover_193
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_194 :
    historyCheck 5 ⟨[3, 2, 10, 5, 0, 16, 5], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 10, 5, 0, 16, 5], some 12⟩
    [] h10_parent_cover_194
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_195 :
    historyCheck 6 ⟨[6, 5, 0, 11, 1, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 0, 11, 1, 12, 12], some 4⟩
    [⟨[3, 2, 10, 5, 0, 16, 5], some 12⟩] h10_parent_cover_195
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_194

private theorem h10_negative_196 :
    historyCheck 7 ⟨[12, 10, 1, 2, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 1, 2, 4, 5, 5], some 10⟩
    [⟨[6, 5, 0, 11, 1, 12, 12], some 4⟩] h10_parent_cover_196
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_195

private theorem h10_negative_197 :
    historyCheck 7 ⟨[12, 10, 1, 2, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 1, 2, 4, 14, 14], some 10⟩
    [] h10_parent_cover_197
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_198 :
    historyCheck 7 ⟨[12, 10, 1, 2, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 1, 2, 13, 14, 5], some 10⟩
    [] h10_parent_cover_198
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_199 :
    historyCheck 7 ⟨[12, 10, 1, 11, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 1, 11, 4, 5, 14], some 10⟩
    [] h10_parent_cover_199
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_200 :
    historyCheck 7 ⟨[12, 10, 1, 11, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 1, 11, 13, 5, 5], some 10⟩
    [] h10_parent_cover_200
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_201 :
    historyCheck 4 ⟨[1, 11, 4, 13, 13, 11, 3], some 16⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 11, 4, 13, 13, 11, 3], some 16⟩
    [] h10_parent_cover_201
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_202 :
    historyCheck 4 ⟨[12, 9, 0, 7, 1, 2, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 1, 2, 6], none⟩
    [] h10_parent_cover_202
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_203 :
    historyCheck 3 ⟨[6, 4, 10, 3, 0, 11, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 3, 0, 11, 7], none⟩
    [] h10_parent_cover_203
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_204 :
    historyCheck 4 ⟨[12, 9, 0, 7, 1, 2, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 1, 2, 15], none⟩
    [⟨[6, 4, 10, 3, 0, 11, 7], none⟩] h10_parent_cover_204
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_203

private theorem h10_negative_205 :
    historyCheck 1 ⟨[1, 11, 2, 0, 15, 3, 3], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 2, 0, 15, 3, 3], none⟩
    [] h10_parent_cover_205
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_206 :
    historyCheck 2 ⟨[3, 2, 5, 1, 10, 7, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 1, 10, 7, 6], none⟩
    [⟨[1, 11, 2, 0, 15, 3, 3], none⟩] h10_parent_cover_206
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_205

private theorem h10_negative_207 :
    historyCheck 3 ⟨[6, 4, 10, 3, 0, 15, 12], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 3, 0, 15, 12], none⟩
    [⟨[3, 2, 5, 1, 10, 7, 6], none⟩] h10_parent_cover_207
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_206

private theorem h10_negative_208 :
    historyCheck 4 ⟨[12, 9, 0, 7, 1, 11, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 1, 11, 6], none⟩
    [⟨[6, 4, 10, 3, 0, 15, 12], none⟩] h10_parent_cover_208
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_207

private theorem h10_negative_209 :
    historyCheck 4 ⟨[12, 9, 0, 7, 1, 11, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 1, 11, 15], none⟩
    [] h10_parent_cover_209
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_210 :
    historyCheck 1 ⟨[1, 11, 2, 0, 16, 4, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 2, 0, 16, 4, 10], none⟩
    [] h10_parent_cover_210
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_211 :
    historyCheck 2 ⟨[3, 2, 5, 1, 12, 10, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 1, 12, 10, 1], none⟩
    [⟨[1, 11, 2, 0, 16, 4, 10], none⟩] h10_parent_cover_211
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_210

private theorem h10_negative_212 :
    historyCheck 3 ⟨[6, 4, 10, 3, 5, 1, 3], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 3, 5, 1, 3], none⟩
    [⟨[3, 2, 5, 1, 12, 10, 1], none⟩] h10_parent_cover_212
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_211

private theorem h10_negative_213 :
    historyCheck 4 ⟨[12, 9, 0, 7, 10, 2, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 10, 2, 6], none⟩
    [⟨[6, 4, 10, 3, 5, 1, 3], none⟩] h10_parent_cover_213
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_212

private theorem h10_negative_214 :
    historyCheck 4 ⟨[12, 9, 0, 7, 10, 2, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 10, 2, 15], none⟩
    [] h10_parent_cover_214
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_215 :
    historyCheck 4 ⟨[12, 9, 0, 7, 10, 11, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 10, 11, 6], none⟩
    [] h10_parent_cover_215
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_216 :
    historyCheck 2 ⟨[3, 2, 5, 1, 12, 12, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 1, 12, 12, 8], none⟩
    [] h10_parent_cover_216
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_217 :
    historyCheck 3 ⟨[6, 4, 10, 3, 5, 5, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 3, 5, 5, 17], none⟩
    [⟨[3, 2, 5, 1, 12, 12, 8], none⟩] h10_parent_cover_217
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_216

private theorem h10_negative_218 :
    historyCheck 4 ⟨[12, 9, 0, 7, 10, 11, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 7, 10, 11, 15], none⟩
    [⟨[6, 4, 10, 3, 5, 5, 17], none⟩] h10_parent_cover_218
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_217

private theorem h10_negative_219 :
    historyCheck 3 ⟨[6, 4, 10, 7, 10, 10, 12], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 7, 10, 10, 12], none⟩
    [] h10_parent_cover_219
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_220 :
    historyCheck 4 ⟨[12, 9, 0, 16, 1, 2, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 1, 2, 6], none⟩
    [⟨[6, 4, 10, 7, 10, 10, 12], none⟩] h10_parent_cover_220
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_219

private theorem h10_negative_221 :
    historyCheck 4 ⟨[12, 9, 0, 16, 1, 2, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 1, 2, 15], none⟩
    [] h10_parent_cover_221
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_222 :
    historyCheck 4 ⟨[12, 9, 0, 16, 1, 11, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 1, 11, 6], none⟩
    [] h10_parent_cover_222
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_223 :
    historyCheck 3 ⟨[6, 4, 10, 7, 10, 15, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 7, 10, 15, 7], none⟩
    [] h10_parent_cover_223
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_224 :
    historyCheck 4 ⟨[12, 9, 0, 16, 1, 11, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 1, 11, 15], none⟩
    [⟨[6, 4, 10, 7, 10, 15, 7], none⟩] h10_parent_cover_224
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_223

private theorem h10_negative_225 :
    historyCheck 4 ⟨[12, 9, 0, 16, 10, 2, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 10, 2, 6], none⟩
    [] h10_parent_cover_225
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_226 :
    historyCheck 3 ⟨[6, 4, 10, 7, 15, 0, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 7, 15, 0, 17], none⟩
    [] h10_parent_cover_226
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_227 :
    historyCheck 4 ⟨[12, 9, 0, 16, 10, 2, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 10, 2, 15], none⟩
    [⟨[6, 4, 10, 7, 15, 0, 17], none⟩] h10_parent_cover_227
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_226

private theorem h10_negative_228 :
    historyCheck 2 ⟨[3, 2, 5, 3, 17, 12, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 3, 17, 12, 1], none⟩
    [] h10_parent_cover_228
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_229 :
    historyCheck 3 ⟨[6, 4, 10, 7, 15, 5, 3], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 10, 7, 15, 5, 3], none⟩
    [⟨[3, 2, 5, 3, 17, 12, 1], none⟩] h10_parent_cover_229
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_228

private theorem h10_negative_230 :
    historyCheck 4 ⟨[12, 9, 0, 16, 10, 11, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 10, 11, 6], none⟩
    [⟨[6, 4, 10, 7, 15, 5, 3], none⟩] h10_parent_cover_230
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_229

private theorem h10_negative_231 :
    historyCheck 4 ⟨[12, 9, 0, 16, 10, 11, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 0, 16, 10, 11, 15], none⟩
    [] h10_parent_cover_231
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_232 :
    historyCheck 5 ⟨[3, 2, 10, 7, 8, 3, 8], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 10, 7, 8, 3, 8], some 12⟩
    [⟨[1, 11, 4, 13, 13, 11, 3], some 16⟩, ⟨[12, 9, 0, 7, 1, 2, 6], none⟩, ⟨[12, 9, 0, 7, 1, 2, 15], none⟩, ⟨[12, 9, 0, 7, 1, 11, 6], none⟩, ⟨[12, 9, 0, 7, 1, 11, 15], none⟩, ⟨[12, 9, 0, 7, 10, 2, 6], none⟩, ⟨[12, 9, 0, 7, 10, 2, 15], none⟩, ⟨[12, 9, 0, 7, 10, 11, 6], none⟩, ⟨[12, 9, 0, 7, 10, 11, 15], none⟩, ⟨[12, 9, 0, 16, 1, 2, 6], none⟩, ⟨[12, 9, 0, 16, 1, 2, 15], none⟩, ⟨[12, 9, 0, 16, 1, 11, 6], none⟩, ⟨[12, 9, 0, 16, 1, 11, 15], none⟩, ⟨[12, 9, 0, 16, 10, 2, 6], none⟩, ⟨[12, 9, 0, 16, 10, 2, 15], none⟩, ⟨[12, 9, 0, 16, 10, 11, 6], none⟩, ⟨[12, 9, 0, 16, 10, 11, 15], none⟩] h10_parent_cover_232
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_201
  · exact h10_negative_202
  · exact h10_negative_204
  · exact h10_negative_208
  · exact h10_negative_209
  · exact h10_negative_213
  · exact h10_negative_214
  · exact h10_negative_215
  · exact h10_negative_218
  · exact h10_negative_220
  · exact h10_negative_221
  · exact h10_negative_222
  · exact h10_negative_224
  · exact h10_negative_225
  · exact h10_negative_227
  · exact h10_negative_230
  · exact h10_negative_231

private theorem h10_negative_233 :
    historyCheck 6 ⟨[6, 5, 0, 15, 16, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 0, 15, 16, 6, 17], some 4⟩
    [⟨[3, 2, 10, 7, 8, 3, 8], some 12⟩] h10_parent_cover_233
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_232

private theorem h10_negative_234 :
    historyCheck 7 ⟨[12, 10, 1, 11, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 1, 11, 13, 14, 14], some 10⟩
    [⟨[6, 5, 0, 15, 16, 6, 17], some 4⟩] h10_parent_cover_234
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_233

private theorem h10_negative_235 :
    historyCheck 7 ⟨[12, 10, 10, 2, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 10, 2, 4, 14, 5], some 10⟩
    [] h10_parent_cover_235
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_236 :
    historyCheck 7 ⟨[12, 10, 10, 11, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 10, 11, 4, 5, 5], some 10⟩
    [] h10_parent_cover_236
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_237 :
    historyCheck 4 ⟨[1, 11, 5, 16, 2, 6, 14], some 0⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 11, 5, 16, 2, 6, 14], some 0⟩
    [] h10_parent_cover_237
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_238 :
    historyCheck 2 ⟨[3, 2, 5, 14, 13, 1, 5], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 14, 13, 1, 5], none⟩
    [] h10_parent_cover_238
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_239 :
    historyCheck 3 ⟨[6, 4, 11, 9, 7, 3, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 11, 9, 7, 3, 10], none⟩
    [⟨[3, 2, 5, 14, 13, 1, 5], none⟩] h10_parent_cover_239
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_238

private theorem h10_negative_240 :
    historyCheck 4 ⟨[12, 9, 2, 9, 15, 7, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 2, 9, 15, 7, 1], none⟩
    [⟨[6, 4, 11, 9, 7, 3, 10], none⟩] h10_parent_cover_240
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_239

private theorem h10_negative_241 :
    historyCheck 3 ⟨[6, 4, 11, 4, 7, 13, 14], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 11, 4, 7, 13, 14], none⟩
    [] h10_parent_cover_241
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_242 :
    historyCheck 4 ⟨[12, 9, 2, 9, 15, 7, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 2, 9, 15, 7, 10], none⟩
    [⟨[6, 4, 11, 4, 7, 13, 14], none⟩] h10_parent_cover_242
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_241

private theorem h10_negative_243 :
    historyCheck 1 ⟨[1, 11, 2, 6, 1, 14, 9], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 2, 6, 1, 14, 9], none⟩
    [] h10_parent_cover_243
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_244 :
    historyCheck 2 ⟨[3, 2, 5, 12, 3, 9, 0], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 12, 3, 9, 0], none⟩
    [⟨[1, 11, 2, 6, 1, 14, 9], none⟩] h10_parent_cover_244
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_243

private theorem h10_negative_245 :
    historyCheck 3 ⟨[6, 4, 11, 4, 7, 18, 0], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 11, 4, 7, 18, 0], none⟩
    [⟨[3, 2, 5, 12, 3, 9, 0], none⟩] h10_parent_cover_245
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_244

private theorem h10_negative_246 :
    historyCheck 4 ⟨[12, 9, 2, 9, 15, 16, 1], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 2, 9, 15, 16, 1], none⟩
    [⟨[6, 4, 11, 4, 7, 18, 0], none⟩] h10_parent_cover_246
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_245

private theorem h10_negative_247 :
    historyCheck 1 ⟨[1, 11, 2, 7, 6, 11, 15], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 2, 7, 6, 11, 15], none⟩
    [] h10_parent_cover_247
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_248 :
    historyCheck 2 ⟨[3, 2, 5, 14, 13, 3, 12], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 2, 5, 14, 13, 3, 12], none⟩
    [⟨[1, 11, 2, 7, 6, 11, 15], none⟩] h10_parent_cover_248
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_247

private theorem h10_negative_249 :
    historyCheck 3 ⟨[6, 4, 11, 9, 7, 8, 5], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 4, 11, 9, 7, 8, 5], none⟩
    [⟨[3, 2, 5, 14, 13, 3, 12], none⟩] h10_parent_cover_249
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_248

private theorem h10_negative_250 :
    historyCheck 4 ⟨[12, 9, 2, 9, 15, 16, 10], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 9, 2, 9, 15, 16, 10], none⟩
    [⟨[6, 4, 11, 9, 7, 8, 5], none⟩] h10_parent_cover_250
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_249

private theorem h10_negative_251 :
    historyCheck 5 ⟨[3, 2, 12, 12, 5, 13, 8], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 12, 12, 5, 13, 8], some 2⟩
    [⟨[1, 11, 5, 16, 2, 6, 14], some 0⟩, ⟨[12, 9, 2, 9, 15, 7, 1], none⟩, ⟨[12, 9, 2, 9, 15, 7, 10], none⟩, ⟨[12, 9, 2, 9, 15, 16, 1], none⟩, ⟨[12, 9, 2, 9, 15, 16, 10], none⟩] h10_parent_cover_251
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_237
  · exact h10_negative_240
  · exact h10_negative_242
  · exact h10_negative_246
  · exact h10_negative_250

private theorem h10_negative_252 :
    historyCheck 6 ⟨[6, 5, 5, 5, 12, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 5, 5, 12, 6, 17], some 4⟩
    [⟨[3, 2, 12, 12, 5, 13, 8], some 2⟩] h10_parent_cover_252
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_251

private theorem h10_negative_253 :
    historyCheck 7 ⟨[12, 10, 10, 11, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 10, 11, 4, 14, 14], some 10⟩
    [⟨[6, 5, 5, 5, 12, 6, 17], some 4⟩] h10_parent_cover_253
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_252

private theorem h10_negative_254 :
    historyCheck 4 ⟨[1, 11, 5, 16, 3, 9, 2], some 16⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 11, 5, 16, 3, 9, 2], some 16⟩
    [] h10_parent_cover_254
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_255 :
    historyCheck 5 ⟨[3, 2, 12, 12, 7, 18, 5], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 2, 12, 12, 7, 18, 5], some 12⟩
    [⟨[1, 11, 5, 16, 3, 9, 2], some 16⟩] h10_parent_cover_255
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_254

private theorem h10_negative_256 :
    historyCheck 6 ⟨[6, 5, 5, 5, 16, 16, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 5, 5, 5, 16, 16, 12], some 4⟩
    [⟨[3, 2, 12, 12, 7, 18, 5], some 12⟩] h10_parent_cover_256
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_255

private theorem h10_negative_257 :
    historyCheck 7 ⟨[12, 10, 10, 11, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[12, 10, 10, 11, 13, 14, 5], some 10⟩
    [⟨[6, 5, 5, 5, 16, 16, 12], some 4⟩] h10_parent_cover_257
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_256

private theorem h10_negative_258 :
    historyCheck 8 ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩
    [⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩, ⟨[12, 1, 1, 11, 4, 5, 5], some 10⟩, ⟨[12, 1, 1, 11, 4, 14, 14], some 10⟩, ⟨[12, 1, 1, 11, 13, 14, 5], some 10⟩, ⟨[12, 1, 10, 11, 4, 14, 5], some 10⟩, ⟨[12, 10, 1, 2, 4, 5, 5], some 10⟩, ⟨[12, 10, 1, 2, 4, 14, 14], some 10⟩, ⟨[12, 10, 1, 2, 13, 14, 5], some 10⟩, ⟨[12, 10, 1, 11, 4, 5, 14], some 10⟩, ⟨[12, 10, 1, 11, 13, 5, 5], some 10⟩, ⟨[12, 10, 1, 11, 13, 14, 14], some 10⟩, ⟨[12, 10, 10, 2, 4, 14, 5], some 10⟩, ⟨[12, 10, 10, 11, 4, 5, 5], some 10⟩, ⟨[12, 10, 10, 11, 4, 14, 14], some 10⟩, ⟨[12, 10, 10, 11, 13, 14, 5], some 10⟩] h10_parent_cover_258
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_188
  · exact h10_negative_190
  · exact h10_negative_191
  · exact h10_negative_192
  · exact h10_negative_193
  · exact h10_negative_196
  · exact h10_negative_197
  · exact h10_negative_198
  · exact h10_negative_199
  · exact h10_negative_200
  · exact h10_negative_234
  · exact h10_negative_235
  · exact h10_negative_236
  · exact h10_negative_253
  · exact h10_negative_257

private theorem h10_negative_259 :
    historyCheck 9 ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩
    [⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩] h10_parent_cover_259
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_258

private theorem h10_negative_260 :
    historyCheck 10 ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩
    [⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩] h10_parent_cover_260
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_259

private theorem h10_negative_261 :
    historyCheck 5 ⟨[3, 5, 4, 15, 5, 8, 6], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 5, 4, 15, 5, 8, 6], some 2⟩
    [] h10_parent_cover_261
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_262 :
    historyCheck 6 ⟨[6, 10, 9, 10, 11, 16, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 9, 10, 11, 16, 12], some 4⟩
    [⟨[3, 5, 4, 15, 5, 8, 6], some 2⟩] h10_parent_cover_262
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_261

private theorem h10_negative_263 :
    historyCheck 7 ⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩
    [⟨[6, 10, 9, 10, 11, 16, 12], some 4⟩] h10_parent_cover_263
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_262

private theorem h10_negative_264 :
    historyCheck 6 ⟨[6, 10, 9, 15, 1, 12, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 10, 9, 15, 1, 12, 12], some 4⟩
    [] h10_parent_cover_264
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_265 :
    historyCheck 7 ⟨[13, 1, 0, 11, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 1, 0, 11, 4, 5, 5], some 10⟩
    [⟨[6, 10, 9, 15, 1, 12, 12], some 4⟩] h10_parent_cover_265
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_264

private theorem h10_negative_266 :
    historyCheck 7 ⟨[13, 1, 0, 11, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 1, 0, 11, 4, 14, 14], some 10⟩
    [] h10_parent_cover_266
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_267 :
    historyCheck 7 ⟨[13, 1, 0, 11, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 1, 0, 11, 13, 14, 5], some 10⟩
    [] h10_parent_cover_267
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_268 :
    historyCheck 7 ⟨[13, 10, 0, 2, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 0, 2, 4, 5, 5], some 10⟩
    [] h10_parent_cover_268
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_269 :
    historyCheck 7 ⟨[13, 10, 0, 2, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 0, 2, 4, 14, 14], some 10⟩
    [] h10_parent_cover_269
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_270 :
    historyCheck 7 ⟨[13, 10, 0, 2, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 0, 2, 13, 14, 5], some 10⟩
    [] h10_parent_cover_270
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_271 :
    historyCheck 7 ⟨[13, 10, 0, 11, 4, 5, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 0, 11, 4, 5, 14], some 10⟩
    [] h10_parent_cover_271
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_272 :
    historyCheck 7 ⟨[13, 10, 0, 11, 13, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 0, 11, 13, 5, 5], some 10⟩
    [] h10_parent_cover_272
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_273 :
    historyCheck 7 ⟨[13, 10, 0, 11, 13, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 0, 11, 13, 14, 14], some 10⟩
    [] h10_parent_cover_273
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_274 :
    historyCheck 3 ⟨[6, 2, 2, 13, 11, 3, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 13, 11, 3, 4], none⟩
    [] h10_parent_cover_274
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_275 :
    historyCheck 4 ⟨[12, 4, 5, 7, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 3, 7, 8], none⟩
    [⟨[6, 2, 2, 13, 11, 3, 4], none⟩] h10_parent_cover_275
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_274

private theorem h10_negative_276 :
    historyCheck 4 ⟨[12, 4, 5, 7, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 3, 7, 17], none⟩
    [] h10_parent_cover_276
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_277 :
    historyCheck 4 ⟨[12, 4, 5, 7, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 3, 16, 8], none⟩
    [] h10_parent_cover_277
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_278 :
    historyCheck 3 ⟨[6, 2, 2, 13, 11, 7, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 13, 11, 7, 18], none⟩
    [] h10_parent_cover_278
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_279 :
    historyCheck 4 ⟨[12, 4, 5, 7, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 3, 16, 17], none⟩
    [⟨[6, 2, 2, 13, 11, 7, 18], none⟩] h10_parent_cover_279
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_278

private theorem h10_negative_280 :
    historyCheck 4 ⟨[12, 4, 5, 7, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 12, 7, 8], none⟩
    [] h10_parent_cover_280
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_281 :
    historyCheck 3 ⟨[6, 2, 2, 13, 15, 13, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 13, 15, 13, 8], none⟩
    [] h10_parent_cover_281
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_282 :
    historyCheck 4 ⟨[12, 4, 5, 7, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 12, 7, 17], none⟩
    [⟨[6, 2, 2, 13, 15, 13, 8], none⟩] h10_parent_cover_282
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_281

private theorem h10_negative_283 :
    historyCheck 1 ⟨[1, 10, 10, 2, 18, 18, 12], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 10, 10, 2, 18, 18, 12], none⟩
    [] h10_parent_cover_283
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_284 :
    historyCheck 2 ⟨[3, 1, 1, 6, 17, 18, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 1, 1, 6, 17, 18, 6], none⟩
    [⟨[1, 10, 10, 2, 18, 18, 12], none⟩] h10_parent_cover_284
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_283

private theorem h10_negative_285 :
    historyCheck 3 ⟨[6, 2, 2, 13, 15, 17, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 13, 15, 17, 13], none⟩
    [⟨[3, 1, 1, 6, 17, 18, 6], none⟩] h10_parent_cover_285
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_284

private theorem h10_negative_286 :
    historyCheck 4 ⟨[12, 4, 5, 7, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 12, 16, 8], none⟩
    [⟨[6, 2, 2, 13, 15, 17, 13], none⟩] h10_parent_cover_286
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_285

private theorem h10_negative_287 :
    historyCheck 4 ⟨[12, 4, 5, 7, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 7, 12, 16, 17], none⟩
    [] h10_parent_cover_287
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_288 :
    historyCheck 4 ⟨[12, 4, 5, 16, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 3, 7, 8], none⟩
    [] h10_parent_cover_288
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_289 :
    historyCheck 2 ⟨[3, 1, 1, 9, 0, 11, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 1, 1, 9, 0, 11, 18], none⟩
    [] h10_parent_cover_289
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_290 :
    historyCheck 3 ⟨[6, 2, 2, 18, 1, 3, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 18, 1, 3, 18], none⟩
    [⟨[3, 1, 1, 9, 0, 11, 18], none⟩] h10_parent_cover_290
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_289

private theorem h10_negative_291 :
    historyCheck 4 ⟨[12, 4, 5, 16, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 3, 7, 17], none⟩
    [⟨[6, 2, 2, 18, 1, 3, 18], none⟩] h10_parent_cover_291
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_290

private theorem h10_negative_292 :
    historyCheck 3 ⟨[6, 2, 2, 18, 1, 8, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 18, 1, 8, 4], none⟩
    [] h10_parent_cover_292
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_293 :
    historyCheck 4 ⟨[12, 4, 5, 16, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 3, 16, 8], none⟩
    [⟨[6, 2, 2, 18, 1, 8, 4], none⟩] h10_parent_cover_293
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_292

private theorem h10_negative_294 :
    historyCheck 4 ⟨[12, 4, 5, 16, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 3, 16, 17], none⟩
    [] h10_parent_cover_294
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_295 :
    historyCheck 3 ⟨[6, 2, 2, 18, 5, 13, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 18, 5, 13, 13], none⟩
    [] h10_parent_cover_295
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_296 :
    historyCheck 4 ⟨[12, 4, 5, 16, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 12, 7, 8], none⟩
    [⟨[6, 2, 2, 18, 5, 13, 13], none⟩] h10_parent_cover_296
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_295

private theorem h10_negative_297 :
    historyCheck 4 ⟨[12, 4, 5, 16, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 12, 7, 17], none⟩
    [] h10_parent_cover_297
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_298 :
    historyCheck 4 ⟨[12, 4, 5, 16, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 12, 16, 8], none⟩
    [] h10_parent_cover_298
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_299 :
    historyCheck 3 ⟨[6, 2, 2, 18, 5, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 2, 18, 5, 18, 8], none⟩
    [] h10_parent_cover_299
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_300 :
    historyCheck 4 ⟨[12, 4, 5, 16, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 5, 16, 12, 16, 17], none⟩
    [⟨[6, 2, 2, 18, 5, 18, 8], none⟩] h10_parent_cover_300
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_299

private theorem h10_negative_301 :
    historyCheck 4 ⟨[12, 4, 14, 7, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 3, 7, 8], none⟩
    [] h10_parent_cover_301
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_302 :
    historyCheck 2 ⟨[3, 1, 3, 11, 15, 6, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 1, 3, 11, 15, 6, 4], none⟩
    [] h10_parent_cover_302
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_303 :
    historyCheck 3 ⟨[6, 2, 7, 3, 11, 13, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 3, 11, 13, 8], none⟩
    [⟨[3, 1, 3, 11, 15, 6, 4], none⟩] h10_parent_cover_303
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_302

private theorem h10_negative_304 :
    historyCheck 4 ⟨[12, 4, 14, 7, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 3, 7, 17], none⟩
    [⟨[6, 2, 7, 3, 11, 13, 8], none⟩] h10_parent_cover_304
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_303

private theorem h10_negative_305 :
    historyCheck 3 ⟨[6, 2, 7, 3, 11, 17, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 3, 11, 17, 13], none⟩
    [] h10_parent_cover_305
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_306 :
    historyCheck 4 ⟨[12, 4, 14, 7, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 3, 16, 8], none⟩
    [⟨[6, 2, 7, 3, 11, 17, 13], none⟩] h10_parent_cover_306
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_305

private theorem h10_negative_307 :
    historyCheck 4 ⟨[12, 4, 14, 7, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 3, 16, 17], none⟩
    [] h10_parent_cover_307
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_308 :
    historyCheck 3 ⟨[6, 2, 7, 3, 16, 3, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 3, 16, 3, 4], none⟩
    [] h10_parent_cover_308
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_309 :
    historyCheck 4 ⟨[12, 4, 14, 7, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 12, 7, 8], none⟩
    [⟨[6, 2, 7, 3, 16, 3, 4], none⟩] h10_parent_cover_309
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_308

private theorem h10_negative_310 :
    historyCheck 4 ⟨[12, 4, 14, 7, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 12, 7, 17], none⟩
    [] h10_parent_cover_310
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_311 :
    historyCheck 4 ⟨[12, 4, 14, 7, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 12, 16, 8], none⟩
    [] h10_parent_cover_311
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_312 :
    historyCheck 3 ⟨[6, 2, 7, 3, 16, 7, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 3, 16, 7, 18], none⟩
    [] h10_parent_cover_312
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_313 :
    historyCheck 4 ⟨[12, 4, 14, 7, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 7, 12, 16, 17], none⟩
    [⟨[6, 2, 7, 3, 16, 7, 18], none⟩] h10_parent_cover_313
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_312

private theorem h10_negative_314 :
    historyCheck 2 ⟨[3, 1, 3, 14, 0, 6, 16], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 1, 3, 14, 0, 6, 16], none⟩
    [] h10_parent_cover_314
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_315 :
    historyCheck 3 ⟨[6, 2, 7, 8, 1, 13, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 8, 1, 13, 13], none⟩
    [⟨[3, 1, 3, 14, 0, 6, 16], none⟩] h10_parent_cover_315
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_314

private theorem h10_negative_316 :
    historyCheck 4 ⟨[12, 4, 14, 16, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 3, 7, 8], none⟩
    [⟨[6, 2, 7, 8, 1, 13, 13], none⟩] h10_parent_cover_316
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_315

private theorem h10_negative_317 :
    historyCheck 4 ⟨[12, 4, 14, 16, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 3, 7, 17], none⟩
    [] h10_parent_cover_317
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_318 :
    historyCheck 4 ⟨[12, 4, 14, 16, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 3, 16, 8], none⟩
    [] h10_parent_cover_318
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_319 :
    historyCheck 1 ⟨[1, 10, 11, 6, 10, 4, 2], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 10, 11, 6, 10, 4, 2], none⟩
    [] h10_parent_cover_319
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_320 :
    historyCheck 2 ⟨[3, 1, 3, 14, 0, 9, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 1, 3, 14, 0, 9, 4], none⟩
    [⟨[1, 10, 11, 6, 10, 4, 2], none⟩] h10_parent_cover_320
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_319

private theorem h10_negative_321 :
    historyCheck 3 ⟨[6, 2, 7, 8, 1, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 8, 1, 18, 8], none⟩
    [⟨[3, 1, 3, 14, 0, 9, 4], none⟩] h10_parent_cover_321
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_320

private theorem h10_negative_322 :
    historyCheck 4 ⟨[12, 4, 14, 16, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 3, 16, 17], none⟩
    [⟨[6, 2, 7, 8, 1, 18, 8], none⟩] h10_parent_cover_322
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_321

private theorem h10_negative_323 :
    historyCheck 4 ⟨[12, 4, 14, 16, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 12, 7, 8], none⟩
    [] h10_parent_cover_323
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_324 :
    historyCheck 1 ⟨[1, 10, 11, 6, 11, 5, 9], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 10, 11, 6, 11, 5, 9], none⟩
    [] h10_parent_cover_324
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_325 :
    historyCheck 2 ⟨[3, 1, 3, 14, 2, 11, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 1, 3, 14, 2, 11, 18], none⟩
    [⟨[1, 10, 11, 6, 11, 5, 9], none⟩] h10_parent_cover_325
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_324

private theorem h10_negative_326 :
    historyCheck 3 ⟨[6, 2, 7, 8, 6, 3, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 8, 6, 3, 18], none⟩
    [⟨[3, 1, 3, 14, 2, 11, 18], none⟩] h10_parent_cover_326
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_325

private theorem h10_negative_327 :
    historyCheck 4 ⟨[12, 4, 14, 16, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 12, 7, 17], none⟩
    [⟨[6, 2, 7, 8, 6, 3, 18], none⟩] h10_parent_cover_327
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_326

private theorem h10_negative_328 :
    historyCheck 3 ⟨[6, 2, 7, 8, 6, 8, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 2, 7, 8, 6, 8, 4], none⟩
    [] h10_parent_cover_328
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_329 :
    historyCheck 4 ⟨[12, 4, 14, 16, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 12, 16, 8], none⟩
    [⟨[6, 2, 7, 8, 6, 8, 4], none⟩] h10_parent_cover_329
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_328

private theorem h10_negative_330 :
    historyCheck 4 ⟨[12, 4, 14, 16, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 4, 14, 16, 12, 16, 17], none⟩
    [] h10_parent_cover_330
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_331 :
    historyCheck 4 ⟨[12, 13, 5, 7, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 3, 7, 8], none⟩
    [] h10_parent_cover_331
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_332 :
    historyCheck 3 ⟨[6, 6, 12, 13, 1, 3, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 13, 1, 3, 18], none⟩
    [] h10_parent_cover_332
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_333 :
    historyCheck 4 ⟨[12, 13, 5, 7, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 3, 7, 17], none⟩
    [⟨[6, 6, 12, 13, 1, 3, 18], none⟩] h10_parent_cover_333
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_332

private theorem h10_negative_334 :
    historyCheck 1 ⟨[1, 11, 12, 12, 14, 16, 5], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 12, 12, 14, 16, 5], none⟩
    [] h10_parent_cover_334
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_335 :
    historyCheck 2 ⟨[3, 3, 6, 6, 10, 13, 11], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 3, 6, 6, 10, 13, 11], none⟩
    [⟨[1, 11, 12, 12, 14, 16, 5], none⟩] h10_parent_cover_335
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_334

private theorem h10_negative_336 :
    historyCheck 3 ⟨[6, 6, 12, 13, 1, 8, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 13, 1, 8, 4], none⟩
    [⟨[3, 3, 6, 6, 10, 13, 11], none⟩] h10_parent_cover_336
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_335

private theorem h10_negative_337 :
    historyCheck 4 ⟨[12, 13, 5, 7, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 3, 16, 8], none⟩
    [⟨[6, 6, 12, 13, 1, 8, 4], none⟩] h10_parent_cover_337
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_336

private theorem h10_negative_338 :
    historyCheck 4 ⟨[12, 13, 5, 7, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 3, 16, 17], none⟩
    [] h10_parent_cover_338
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_339 :
    historyCheck 1 ⟨[1, 11, 12, 12, 15, 17, 12], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 12, 12, 15, 17, 12], none⟩
    [] h10_parent_cover_339
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_340 :
    historyCheck 2 ⟨[3, 3, 6, 6, 12, 16, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 3, 6, 6, 12, 16, 6], none⟩
    [⟨[1, 11, 12, 12, 15, 17, 12], none⟩] h10_parent_cover_340
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_339

private theorem h10_negative_341 :
    historyCheck 3 ⟨[6, 6, 12, 13, 5, 13, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 13, 5, 13, 13], none⟩
    [⟨[3, 3, 6, 6, 12, 16, 6], none⟩] h10_parent_cover_341
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_340

private theorem h10_negative_342 :
    historyCheck 4 ⟨[12, 13, 5, 7, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 12, 7, 8], none⟩
    [⟨[6, 6, 12, 13, 5, 13, 13], none⟩] h10_parent_cover_342
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_341

private theorem h10_negative_343 :
    historyCheck 4 ⟨[12, 13, 5, 7, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 12, 7, 17], none⟩
    [] h10_parent_cover_343
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_344 :
    historyCheck 4 ⟨[12, 13, 5, 7, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 12, 16, 8], none⟩
    [] h10_parent_cover_344
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_345 :
    historyCheck 2 ⟨[3, 3, 6, 6, 12, 18, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 3, 6, 6, 12, 18, 13], none⟩
    [] h10_parent_cover_345
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_346 :
    historyCheck 3 ⟨[6, 6, 12, 13, 5, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 13, 5, 18, 8], none⟩
    [⟨[3, 3, 6, 6, 12, 18, 13], none⟩] h10_parent_cover_346
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_345

private theorem h10_negative_347 :
    historyCheck 4 ⟨[12, 13, 5, 7, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 7, 12, 16, 17], none⟩
    [⟨[6, 6, 12, 13, 5, 18, 8], none⟩] h10_parent_cover_347
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_346

private theorem h10_negative_348 :
    historyCheck 3 ⟨[6, 6, 12, 17, 11, 3, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 17, 11, 3, 4], none⟩
    [] h10_parent_cover_348
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_349 :
    historyCheck 4 ⟨[12, 13, 5, 16, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 3, 7, 8], none⟩
    [⟨[6, 6, 12, 17, 11, 3, 4], none⟩] h10_parent_cover_349
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_348

private theorem h10_negative_350 :
    historyCheck 4 ⟨[12, 13, 5, 16, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 3, 7, 17], none⟩
    [] h10_parent_cover_350
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_351 :
    historyCheck 4 ⟨[12, 13, 5, 16, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 3, 16, 8], none⟩
    [] h10_parent_cover_351
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_352 :
    historyCheck 3 ⟨[6, 6, 12, 17, 11, 7, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 17, 11, 7, 18], none⟩
    [] h10_parent_cover_352
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_353 :
    historyCheck 4 ⟨[12, 13, 5, 16, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 3, 16, 17], none⟩
    [⟨[6, 6, 12, 17, 11, 7, 18], none⟩] h10_parent_cover_353
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_352

private theorem h10_negative_354 :
    historyCheck 4 ⟨[12, 13, 5, 16, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 12, 7, 8], none⟩
    [] h10_parent_cover_354
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_355 :
    historyCheck 3 ⟨[6, 6, 12, 17, 15, 13, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 17, 15, 13, 8], none⟩
    [] h10_parent_cover_355
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_356 :
    historyCheck 4 ⟨[12, 13, 5, 16, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 12, 7, 17], none⟩
    [⟨[6, 6, 12, 17, 15, 13, 8], none⟩] h10_parent_cover_356
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_355

private theorem h10_negative_357 :
    historyCheck 2 ⟨[3, 3, 6, 8, 17, 18, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 3, 6, 8, 17, 18, 6], none⟩
    [] h10_parent_cover_357
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_358 :
    historyCheck 3 ⟨[6, 6, 12, 17, 15, 17, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 12, 17, 15, 17, 13], none⟩
    [⟨[3, 3, 6, 8, 17, 18, 6], none⟩] h10_parent_cover_358
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_357

private theorem h10_negative_359 :
    historyCheck 4 ⟨[12, 13, 5, 16, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 12, 16, 8], none⟩
    [⟨[6, 6, 12, 17, 15, 17, 13], none⟩] h10_parent_cover_359
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_358

private theorem h10_negative_360 :
    historyCheck 4 ⟨[12, 13, 5, 16, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 5, 16, 12, 16, 17], none⟩
    [] h10_parent_cover_360
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_361 :
    historyCheck 3 ⟨[6, 6, 17, 3, 1, 13, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 3, 1, 13, 13], none⟩
    [] h10_parent_cover_361
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_362 :
    historyCheck 4 ⟨[12, 13, 14, 7, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 3, 7, 8], none⟩
    [⟨[6, 6, 17, 3, 1, 13, 13], none⟩] h10_parent_cover_362
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_361

private theorem h10_negative_363 :
    historyCheck 4 ⟨[12, 13, 14, 7, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 3, 7, 17], none⟩
    [] h10_parent_cover_363
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_364 :
    historyCheck 4 ⟨[12, 13, 14, 7, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 3, 16, 8], none⟩
    [] h10_parent_cover_364
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_365 :
    historyCheck 3 ⟨[6, 6, 17, 3, 1, 18, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 3, 1, 18, 8], none⟩
    [] h10_parent_cover_365
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_366 :
    historyCheck 4 ⟨[12, 13, 14, 7, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 3, 16, 17], none⟩
    [⟨[6, 6, 17, 3, 1, 18, 8], none⟩] h10_parent_cover_366
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_365

private theorem h10_negative_367 :
    historyCheck 4 ⟨[12, 13, 14, 7, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 12, 7, 8], none⟩
    [] h10_parent_cover_367
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_368 :
    historyCheck 3 ⟨[6, 6, 17, 3, 6, 3, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 3, 6, 3, 18], none⟩
    [] h10_parent_cover_368
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_369 :
    historyCheck 4 ⟨[12, 13, 14, 7, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 12, 7, 17], none⟩
    [⟨[6, 6, 17, 3, 6, 3, 18], none⟩] h10_parent_cover_369
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_368

private theorem h10_negative_370 :
    historyCheck 2 ⟨[3, 3, 8, 11, 12, 13, 11], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 3, 8, 11, 12, 13, 11], none⟩
    [] h10_parent_cover_370
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_371 :
    historyCheck 3 ⟨[6, 6, 17, 3, 6, 8, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 3, 6, 8, 4], none⟩
    [⟨[3, 3, 8, 11, 12, 13, 11], none⟩] h10_parent_cover_371
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_370

private theorem h10_negative_372 :
    historyCheck 4 ⟨[12, 13, 14, 7, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 12, 16, 8], none⟩
    [⟨[6, 6, 17, 3, 6, 8, 4], none⟩] h10_parent_cover_372
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_371

private theorem h10_negative_373 :
    historyCheck 4 ⟨[12, 13, 14, 7, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 7, 12, 16, 17], none⟩
    [] h10_parent_cover_373
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_374 :
    historyCheck 4 ⟨[12, 13, 14, 16, 3, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 3, 7, 8], none⟩
    [] h10_parent_cover_374
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_375 :
    historyCheck 1 ⟨[1, 11, 13, 16, 7, 3, 2], none⟩ = false := by
  apply h10_false_from_parent_cover 0 ⟨[1, 11, 13, 16, 7, 3, 2], none⟩
    [] h10_parent_cover_375
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_376 :
    historyCheck 2 ⟨[3, 3, 8, 13, 15, 6, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 1 ⟨[3, 3, 8, 13, 15, 6, 4], none⟩
    [⟨[1, 11, 13, 16, 7, 3, 2], none⟩] h10_parent_cover_376
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_375

private theorem h10_negative_377 :
    historyCheck 3 ⟨[6, 6, 17, 7, 11, 13, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 7, 11, 13, 8], none⟩
    [⟨[3, 3, 8, 13, 15, 6, 4], none⟩] h10_parent_cover_377
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_376

private theorem h10_negative_378 :
    historyCheck 4 ⟨[12, 13, 14, 16, 3, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 3, 7, 17], none⟩
    [⟨[6, 6, 17, 7, 11, 13, 8], none⟩] h10_parent_cover_378
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_377

private theorem h10_negative_379 :
    historyCheck 3 ⟨[6, 6, 17, 7, 11, 17, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 7, 11, 17, 13], none⟩
    [] h10_parent_cover_379
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_380 :
    historyCheck 4 ⟨[12, 13, 14, 16, 3, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 3, 16, 8], none⟩
    [⟨[6, 6, 17, 7, 11, 17, 13], none⟩] h10_parent_cover_380
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_379

private theorem h10_negative_381 :
    historyCheck 4 ⟨[12, 13, 14, 16, 3, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 3, 16, 17], none⟩
    [] h10_parent_cover_381
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_382 :
    historyCheck 3 ⟨[6, 6, 17, 7, 16, 3, 4], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 7, 16, 3, 4], none⟩
    [] h10_parent_cover_382
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_383 :
    historyCheck 4 ⟨[12, 13, 14, 16, 12, 7, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 12, 7, 8], none⟩
    [⟨[6, 6, 17, 7, 16, 3, 4], none⟩] h10_parent_cover_383
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_382

private theorem h10_negative_384 :
    historyCheck 4 ⟨[12, 13, 14, 16, 12, 7, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 12, 7, 17], none⟩
    [] h10_parent_cover_384
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_385 :
    historyCheck 4 ⟨[12, 13, 14, 16, 12, 16, 8], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 12, 16, 8], none⟩
    [] h10_parent_cover_385
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_386 :
    historyCheck 3 ⟨[6, 6, 17, 7, 16, 7, 18], none⟩ = false := by
  apply h10_false_from_parent_cover 2 ⟨[6, 6, 17, 7, 16, 7, 18], none⟩
    [] h10_parent_cover_386
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_387 :
    historyCheck 4 ⟨[12, 13, 14, 16, 12, 16, 17], none⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[12, 13, 14, 16, 12, 16, 17], none⟩
    [⟨[6, 6, 17, 7, 16, 7, 18], none⟩] h10_parent_cover_387
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_386

private theorem h10_negative_388 :
    historyCheck 5 ⟨[3, 7, 9, 12, 10, 10, 15], some 16⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 7, 9, 12, 10, 10, 15], some 16⟩
    [⟨[12, 4, 5, 7, 3, 7, 8], none⟩, ⟨[12, 4, 5, 7, 3, 7, 17], none⟩, ⟨[12, 4, 5, 7, 3, 16, 8], none⟩, ⟨[12, 4, 5, 7, 3, 16, 17], none⟩, ⟨[12, 4, 5, 7, 12, 7, 8], none⟩, ⟨[12, 4, 5, 7, 12, 7, 17], none⟩, ⟨[12, 4, 5, 7, 12, 16, 8], none⟩, ⟨[12, 4, 5, 7, 12, 16, 17], none⟩, ⟨[12, 4, 5, 16, 3, 7, 8], none⟩, ⟨[12, 4, 5, 16, 3, 7, 17], none⟩, ⟨[12, 4, 5, 16, 3, 16, 8], none⟩, ⟨[12, 4, 5, 16, 3, 16, 17], none⟩, ⟨[12, 4, 5, 16, 12, 7, 8], none⟩, ⟨[12, 4, 5, 16, 12, 7, 17], none⟩, ⟨[12, 4, 5, 16, 12, 16, 8], none⟩, ⟨[12, 4, 5, 16, 12, 16, 17], none⟩, ⟨[12, 4, 14, 7, 3, 7, 8], none⟩, ⟨[12, 4, 14, 7, 3, 7, 17], none⟩, ⟨[12, 4, 14, 7, 3, 16, 8], none⟩, ⟨[12, 4, 14, 7, 3, 16, 17], none⟩, ⟨[12, 4, 14, 7, 12, 7, 8], none⟩, ⟨[12, 4, 14, 7, 12, 7, 17], none⟩, ⟨[12, 4, 14, 7, 12, 16, 8], none⟩, ⟨[12, 4, 14, 7, 12, 16, 17], none⟩, ⟨[12, 4, 14, 16, 3, 7, 8], none⟩, ⟨[12, 4, 14, 16, 3, 7, 17], none⟩, ⟨[12, 4, 14, 16, 3, 16, 8], none⟩, ⟨[12, 4, 14, 16, 3, 16, 17], none⟩, ⟨[12, 4, 14, 16, 12, 7, 8], none⟩, ⟨[12, 4, 14, 16, 12, 7, 17], none⟩, ⟨[12, 4, 14, 16, 12, 16, 8], none⟩, ⟨[12, 4, 14, 16, 12, 16, 17], none⟩, ⟨[12, 13, 5, 7, 3, 7, 8], none⟩, ⟨[12, 13, 5, 7, 3, 7, 17], none⟩, ⟨[12, 13, 5, 7, 3, 16, 8], none⟩, ⟨[12, 13, 5, 7, 3, 16, 17], none⟩, ⟨[12, 13, 5, 7, 12, 7, 8], none⟩, ⟨[12, 13, 5, 7, 12, 7, 17], none⟩, ⟨[12, 13, 5, 7, 12, 16, 8], none⟩, ⟨[12, 13, 5, 7, 12, 16, 17], none⟩, ⟨[12, 13, 5, 16, 3, 7, 8], none⟩, ⟨[12, 13, 5, 16, 3, 7, 17], none⟩, ⟨[12, 13, 5, 16, 3, 16, 8], none⟩, ⟨[12, 13, 5, 16, 3, 16, 17], none⟩, ⟨[12, 13, 5, 16, 12, 7, 8], none⟩, ⟨[12, 13, 5, 16, 12, 7, 17], none⟩, ⟨[12, 13, 5, 16, 12, 16, 8], none⟩, ⟨[12, 13, 5, 16, 12, 16, 17], none⟩, ⟨[12, 13, 14, 7, 3, 7, 8], none⟩, ⟨[12, 13, 14, 7, 3, 7, 17], none⟩, ⟨[12, 13, 14, 7, 3, 16, 8], none⟩, ⟨[12, 13, 14, 7, 3, 16, 17], none⟩, ⟨[12, 13, 14, 7, 12, 7, 8], none⟩, ⟨[12, 13, 14, 7, 12, 7, 17], none⟩, ⟨[12, 13, 14, 7, 12, 16, 8], none⟩, ⟨[12, 13, 14, 7, 12, 16, 17], none⟩, ⟨[12, 13, 14, 16, 3, 7, 8], none⟩, ⟨[12, 13, 14, 16, 3, 7, 17], none⟩, ⟨[12, 13, 14, 16, 3, 16, 8], none⟩, ⟨[12, 13, 14, 16, 3, 16, 17], none⟩, ⟨[12, 13, 14, 16, 12, 7, 8], none⟩, ⟨[12, 13, 14, 16, 12, 7, 17], none⟩, ⟨[12, 13, 14, 16, 12, 16, 8], none⟩, ⟨[12, 13, 14, 16, 12, 16, 17], none⟩] h10_parent_cover_388
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_275
  · exact h10_negative_276
  · exact h10_negative_277
  · exact h10_negative_279
  · exact h10_negative_280
  · exact h10_negative_282
  · exact h10_negative_286
  · exact h10_negative_287
  · exact h10_negative_288
  · exact h10_negative_291
  · exact h10_negative_293
  · exact h10_negative_294
  · exact h10_negative_296
  · exact h10_negative_297
  · exact h10_negative_298
  · exact h10_negative_300
  · exact h10_negative_301
  · exact h10_negative_304
  · exact h10_negative_306
  · exact h10_negative_307
  · exact h10_negative_309
  · exact h10_negative_310
  · exact h10_negative_311
  · exact h10_negative_313
  · exact h10_negative_316
  · exact h10_negative_317
  · exact h10_negative_318
  · exact h10_negative_322
  · exact h10_negative_323
  · exact h10_negative_327
  · exact h10_negative_329
  · exact h10_negative_330
  · exact h10_negative_331
  · exact h10_negative_333
  · exact h10_negative_337
  · exact h10_negative_338
  · exact h10_negative_342
  · exact h10_negative_343
  · exact h10_negative_344
  · exact h10_negative_347
  · exact h10_negative_349
  · exact h10_negative_350
  · exact h10_negative_351
  · exact h10_negative_353
  · exact h10_negative_354
  · exact h10_negative_356
  · exact h10_negative_359
  · exact h10_negative_360
  · exact h10_negative_362
  · exact h10_negative_363
  · exact h10_negative_364
  · exact h10_negative_366
  · exact h10_negative_367
  · exact h10_negative_369
  · exact h10_negative_372
  · exact h10_negative_373
  · exact h10_negative_374
  · exact h10_negative_378
  · exact h10_negative_380
  · exact h10_negative_381
  · exact h10_negative_383
  · exact h10_negative_384
  · exact h10_negative_385
  · exact h10_negative_387

private theorem h10_negative_389 :
    historyCheck 6 ⟨[6, 15, 9, 5, 2, 2, 12], some 14⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 15, 9, 5, 2, 2, 12], some 14⟩
    [⟨[3, 7, 9, 12, 10, 10, 15], some 16⟩] h10_parent_cover_389
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_388

private theorem h10_negative_390 :
    historyCheck 7 ⟨[13, 10, 9, 11, 4, 5, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 9, 11, 4, 5, 5], some 10⟩
    [⟨[6, 15, 9, 5, 2, 2, 12], some 14⟩] h10_parent_cover_390
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_389

private theorem h10_negative_391 :
    historyCheck 4 ⟨[1, 13, 15, 10, 12, 11, 3], some 16⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 13, 15, 10, 12, 11, 3], some 16⟩
    [] h10_parent_cover_391
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_392 :
    historyCheck 5 ⟨[3, 7, 12, 2, 6, 3, 8], some 12⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 7, 12, 2, 6, 3, 8], some 12⟩
    [⟨[1, 13, 15, 10, 12, 11, 3], some 16⟩] h10_parent_cover_392
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_391

private theorem h10_negative_393 :
    historyCheck 6 ⟨[6, 15, 4, 5, 12, 6, 17], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 15, 4, 5, 12, 6, 17], some 4⟩
    [⟨[3, 7, 12, 2, 6, 3, 8], some 12⟩] h10_parent_cover_393
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_392

private theorem h10_negative_394 :
    historyCheck 7 ⟨[13, 10, 9, 11, 4, 14, 14], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 9, 11, 4, 14, 14], some 10⟩
    [⟨[6, 15, 4, 5, 12, 6, 17], some 4⟩] h10_parent_cover_394
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_393

private theorem h10_negative_395 :
    historyCheck 4 ⟨[1, 13, 15, 10, 13, 13, 12], some 10⟩ = false := by
  apply h10_false_from_parent_cover 3 ⟨[1, 13, 15, 10, 13, 13, 12], some 10⟩
    [] h10_parent_cover_395
  intro p hp
  simp only [List.not_mem_nil] at hp

private theorem h10_negative_396 :
    historyCheck 5 ⟨[3, 7, 12, 2, 8, 8, 6], some 2⟩ = false := by
  apply h10_false_from_parent_cover 4 ⟨[3, 7, 12, 2, 8, 8, 6], some 2⟩
    [⟨[1, 13, 15, 10, 13, 13, 12], some 10⟩] h10_parent_cover_396
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_395

private theorem h10_negative_397 :
    historyCheck 6 ⟨[6, 15, 4, 5, 16, 16, 12], some 4⟩ = false := by
  apply h10_false_from_parent_cover 5 ⟨[6, 15, 4, 5, 16, 16, 12], some 4⟩
    [⟨[3, 7, 12, 2, 8, 8, 6], some 2⟩] h10_parent_cover_397
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_396

private theorem h10_negative_398 :
    historyCheck 7 ⟨[13, 10, 9, 11, 13, 14, 5], some 10⟩ = false := by
  apply h10_false_from_parent_cover 6 ⟨[13, 10, 9, 11, 13, 14, 5], some 10⟩
    [⟨[6, 15, 4, 5, 16, 16, 12], some 4⟩] h10_parent_cover_398
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_397

private theorem h10_negative_399 :
    historyCheck 8 ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩ = false := by
  apply h10_false_from_parent_cover 7 ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩
    [⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩, ⟨[13, 1, 0, 11, 4, 5, 5], some 10⟩, ⟨[13, 1, 0, 11, 4, 14, 14], some 10⟩, ⟨[13, 1, 0, 11, 13, 14, 5], some 10⟩, ⟨[13, 10, 0, 2, 4, 5, 5], some 10⟩, ⟨[13, 10, 0, 2, 4, 14, 14], some 10⟩, ⟨[13, 10, 0, 2, 13, 14, 5], some 10⟩, ⟨[13, 10, 0, 11, 4, 5, 14], some 10⟩, ⟨[13, 10, 0, 11, 13, 5, 5], some 10⟩, ⟨[13, 10, 0, 11, 13, 14, 14], some 10⟩, ⟨[13, 10, 9, 11, 4, 5, 5], some 10⟩, ⟨[13, 10, 9, 11, 4, 14, 14], some 10⟩, ⟨[13, 10, 9, 11, 13, 14, 5], some 10⟩] h10_parent_cover_399
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_negative_263
  · exact h10_negative_265
  · exact h10_negative_266
  · exact h10_negative_267
  · exact h10_negative_268
  · exact h10_negative_269
  · exact h10_negative_270
  · exact h10_negative_271
  · exact h10_negative_272
  · exact h10_negative_273
  · exact h10_negative_390
  · exact h10_negative_394
  · exact h10_negative_398

private theorem h10_negative_400 :
    historyCheck 9 ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩ = false := by
  apply h10_false_from_parent_cover 8 ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩
    [⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩] h10_parent_cover_400
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_399

private theorem h10_negative_401 :
    historyCheck 10 ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩ = false := by
  apply h10_false_from_parent_cover 9 ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩
    [⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩] h10_parent_cover_401
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact h10_negative_400

private theorem h10_positive_00 :
    historyCheck 0 ⟨[8, 9, 9, 15, 4, 4], none⟩ = true := by
  decide

private theorem h10_positive_edge_00 :
    ModElevenReady ⟨[8, 9, 9, 15, 4, 4], none⟩ ∧ stepWord ⟨[8, 9, 9, 15, 4, 4], none⟩ = ⟨[17, 9, 9, 10, 9, 8], none⟩ := by
  decide

private theorem h10_positive_01 :
    historyCheck 1 ⟨[17, 9, 9, 10, 9, 8], none⟩ = true :=
  h10_true_from_parent 0 ⟨[8, 9, 9, 15, 4, 4], none⟩ ⟨[17, 9, 9, 10, 9, 8], none⟩
    h10_positive_edge_00.1 h10_positive_edge_00.2 h10_positive_00

private theorem h10_positive_edge_01 :
    ModElevenReady ⟨[17, 9, 9, 10, 9, 8], none⟩ ∧ stepWord ⟨[17, 9, 9, 10, 9, 8], none⟩ = ⟨[8, 8, 0, 1, 0, 18], some 16⟩ := by
  decide

private theorem h10_positive_02 :
    historyCheck 2 ⟨[8, 8, 0, 1, 0, 18], some 16⟩ = true :=
  h10_true_from_parent 1 ⟨[17, 9, 9, 10, 9, 8], none⟩ ⟨[8, 8, 0, 1, 0, 18], some 16⟩
    h10_positive_edge_01.1 h10_positive_edge_01.2 h10_positive_01

private theorem h10_positive_edge_02 :
    ModElevenReady ⟨[8, 8, 0, 1, 0, 18], some 16⟩ ∧ stepWord ⟨[8, 8, 0, 1, 0, 18], some 16⟩ = ⟨[16, 16, 0, 2, 1, 17], some 14⟩ := by
  decide

private theorem h10_positive_03 :
    historyCheck 3 ⟨[16, 16, 0, 2, 1, 17], some 14⟩ = true :=
  h10_true_from_parent 2 ⟨[8, 8, 0, 1, 0, 18], some 16⟩ ⟨[16, 16, 0, 2, 1, 17], some 14⟩
    h10_positive_edge_02.1 h10_positive_edge_02.2 h10_positive_02

private theorem h10_positive_edge_03 :
    ModElevenReady ⟨[16, 16, 0, 2, 1, 17], some 14⟩ ∧ stepWord ⟨[16, 16, 0, 2, 1, 17], some 14⟩ = ⟨[7, 14, 7, 2, 3, 9, 13], none⟩ := by
  decide

private theorem h10_positive_04 :
    historyCheck 4 ⟨[7, 14, 7, 2, 3, 9, 13], none⟩ = true :=
  h10_true_from_parent 3 ⟨[16, 16, 0, 2, 1, 17], some 14⟩ ⟨[7, 14, 7, 2, 3, 9, 13], none⟩
    h10_positive_edge_03.1 h10_positive_edge_03.2 h10_positive_03

private theorem h10_positive_edge_04 :
    ModElevenReady ⟨[7, 14, 7, 2, 3, 9, 13], none⟩ ∧ stepWord ⟨[7, 14, 7, 2, 3, 9, 13], none⟩ = ⟨[15, 8, 15, 4, 7, 9, 7], none⟩ := by
  decide

private theorem h10_positive_05 :
    historyCheck 5 ⟨[15, 8, 15, 4, 7, 9, 7], none⟩ = true :=
  h10_true_from_parent 4 ⟨[7, 14, 7, 2, 3, 9, 13], none⟩ ⟨[15, 8, 15, 4, 7, 9, 7], none⟩
    h10_positive_edge_04.1 h10_positive_edge_04.2 h10_positive_04

private theorem h10_positive_edge_05 :
    ModElevenReady ⟨[15, 8, 15, 4, 7, 9, 7], none⟩ ∧ stepWord ⟨[15, 8, 15, 4, 7, 9, 7], none⟩ = ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩ := by
  decide

private theorem h10_positive_06 :
    historyCheck 6 ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩ = true :=
  h10_true_from_parent 5 ⟨[15, 8, 15, 4, 7, 9, 7], none⟩ ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩
    h10_positive_edge_05.1 h10_positive_edge_05.2 h10_positive_05

private theorem h10_positive_edge_06 :
    ModElevenReady ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩ ∧ stepWord ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩ = ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩ := by
  decide

private theorem h10_positive_07 :
    historyCheck 7 ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩ = true :=
  h10_true_from_parent 6 ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩ ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩
    h10_positive_edge_06.1 h10_positive_edge_06.2 h10_positive_06

private theorem h10_positive_edge_07 :
    ModElevenReady ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩ ∧ stepWord ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩ = ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩ := by
  decide

private theorem h10_positive_08 :
    historyCheck 8 ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩ = true :=
  h10_true_from_parent 7 ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩ ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩
    h10_positive_edge_07.1 h10_positive_edge_07.2 h10_positive_07

private theorem h10_positive_edge_08 :
    ModElevenReady ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩ ∧ stepWord ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩ = ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩ := by
  decide

private theorem h10_positive_09 :
    historyCheck 9 ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩ = true :=
  h10_true_from_parent 8 ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩ ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩
    h10_positive_edge_08.1 h10_positive_edge_08.2 h10_positive_08

private theorem h10_positive_edge_09 :
    ModElevenReady ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩ ∧ stepWord ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩ = ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ := by
  decide

private theorem h10_positive_10 :
    historyCheck 10 ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ = true :=
  h10_true_from_parent 9 ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩ ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩
    h10_positive_edge_09.1 h10_positive_edge_09.2 h10_positive_09

private theorem h10_survivor_value_00 :
    historyCheck 10 ⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩ = decide ((⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_029]
  rfl

private theorem h10_survivor_value_01 :
    historyCheck 10 ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩ = decide ((⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_084]
  rfl

private theorem h10_survivor_value_02 :
    historyCheck 10 ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩ = decide ((⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_099]
  rfl

private theorem h10_survivor_value_03 :
    historyCheck 10 ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩ = decide ((⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_152]
  rfl

private theorem h10_survivor_value_04 :
    historyCheck 10 ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩ = decide ((⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_185]
  rfl

private theorem h10_survivor_value_05 :
    historyCheck 10 ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩ = decide ((⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_260]
  rfl

private theorem h10_survivor_value_06 :
    historyCheck 10 ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ = decide ((⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_positive_10]
  rfl

private theorem h10_survivor_value_07 :
    historyCheck 10 ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩ = decide ((⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩ : Word) = actualTarget) := by
  rw [h10_negative_401]
  rfl

/-- The saved H3 classification reduces this check to its eight exact
survivors. No computation over the rejected 31 rows is repeated here. -/
private theorem survivor_ten_checked :
    survivors8.all (fun w =>
      decide (historyCheck 10 w = decide (w = actualTarget))) = true := by
  apply List.all_eq_true.mpr
  intro w hmem
  simp only [survivors8, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decide_eq_true h10_survivor_value_00
  · exact decide_eq_true h10_survivor_value_01
  · exact decide_eq_true h10_survivor_value_02
  · exact decide_eq_true h10_survivor_value_03
  · exact decide_eq_true h10_survivor_value_04
  · exact decide_eq_true h10_survivor_value_05
  · exact decide_eq_true h10_survivor_value_06
  · exact decide_eq_true h10_survivor_value_07

theorem actual_has_ten_history : ModElevenHistory 10 actualTarget := by
  have hm : actualTarget ∈ survivors8 := by decide
  have hc : historyCheck 10 actualTarget =
      decide (actualTarget = actualTarget) :=
    of_decide_eq_true (List.all_eq_true.mp survivor_ten_checked actualTarget hm)
  apply (history_check_exact 10 actualTarget).mp
  exact hc.trans (by decide)

theorem history_ten_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ModElevenHistory 10 w ↔ w = actualTarget := by
  constructor
  · intro h
    have hs : w ∈ survivors8 :=
      third_image_fibre_mem w hw (history_supplies_third 7 w h)
    have hc : historyCheck 10 w = decide (w = actualTarget) :=
      of_decide_eq_true (List.all_eq_true.mp survivor_ten_checked w hs)
    have ht : historyCheck 10 w = true := (history_check_exact 10 w).mpr h
    exact of_decide_eq_true (hc.symm.trans ht)
  · intro he
    rw [he]
    exact actual_has_ten_history

/-- The accepted stage-five arithmetic invariant supplies the SAME
source at k-n. Every intermediate state is from the canonical orbit. -/
theorem canonical_history_after
    (d q : Nat → Nat) (L n k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i)
    (hk : 5 + n ≤ k) :
    ModElevenHistory n
      (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) := by
  have ha : Admissible L q := NormalizationBridge.admissible_congr
    L (columnSum d L) q
    (NormalizationBridge.canonical_admissible 196 d L hCan) hRep
  let w : Nat → Word := fun j =>
    foldPrefix (iterPairs q L j).1 (iterPairs q L j).2
  have hReady : ∀ j, Ready (w j) := fun j =>
    P196.OriginalArithmeticGuard.ready_foldPrefix
      (CarryHistory.iterPairs_admissible q L j ha)
  have hStep : ∀ j, stepWord (w j) = w (j + 1) := fun j =>
    P196.OriginalArithmeticGuard.stepWord_foldPrefix
      (CarryHistory.iterPairs_admissible q L j ha)
  induction n generalizing k with
  | zero =>
    change ModElevenReady (w k)
    refine ⟨hReady k, ?_⟩
    change V (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) % 11 = 0
    rw [P196.OriginalArithmeticGuard.V_foldPrefix
      (CarryHistory.iterPairs_admissible q L k ha)]
    exact original196_source_mod11_after_five d q L k hCan hRep (by omega)
  | succ n ih =>
    have hp : ModElevenHistory n (w (k - 1)) := ih (k - 1) (by omega)
    refine ⟨w (k - 1), history_ready n _ hp, ?_, hp⟩
    have hi : (k - 1) + 1 = k := by omega
    simpa only [hi] using hStep (k - 1)

theorem literal_history_after (n k : Nat) (hk : 5 + n ≤ k) :
    ModElevenHistory n
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) :=
  canonical_history_after DecimalWidthGrowth.digits196 seed196Columns 3 n k
    seed196_canonical (fun _ _ => rfl) hk


/-- Exact stages zero through fourteen of the original seed trajectory. -/
def startupFifteen : List Word :=
  [⟨[7], some 18⟩,
   ⟨[15], some 16⟩,
   ⟨[6, 13], none⟩,
   ⟨[13, 7], none⟩,
   ⟨[4, 11], some 14⟩,
   ⟨[9, 3], some 10⟩,
   ⟨[18, 7], some 0⟩,
   ⟨[9, 16, 7], none⟩,
   ⟨[10, 6, 14], some 14⟩,
   ⟨[1, 7, 11, 10], none⟩,
   ⟨[2, 15, 3, 2], none⟩,
   ⟨[5, 10, 7, 4], none⟩,
   ⟨[11, 0, 15, 8], none⟩,
   ⟨[2, 2, 6, 14], some 16⟩,
   ⟨[4, 4, 13, 9], some 14⟩]

def TenthHistoryDomain (w : Word) : Prop :=
  w ∈ startupFifteen ∨ ModElevenHistory 10 w

/- Startup computations are separate bounded kernel checks. -/
private theorem h10_startup_row_00 :
    foldPrefix (iterPairs seed196Columns 3 0).1
      (iterPairs seed196Columns 3 0).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_01 :
    foldPrefix (iterPairs seed196Columns 3 1).1
      (iterPairs seed196Columns 3 1).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_02 :
    foldPrefix (iterPairs seed196Columns 3 2).1
      (iterPairs seed196Columns 3 2).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_03 :
    foldPrefix (iterPairs seed196Columns 3 3).1
      (iterPairs seed196Columns 3 3).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_04 :
    foldPrefix (iterPairs seed196Columns 3 4).1
      (iterPairs seed196Columns 3 4).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_05 :
    foldPrefix (iterPairs seed196Columns 3 5).1
      (iterPairs seed196Columns 3 5).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_06 :
    foldPrefix (iterPairs seed196Columns 3 6).1
      (iterPairs seed196Columns 3 6).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_07 :
    foldPrefix (iterPairs seed196Columns 3 7).1
      (iterPairs seed196Columns 3 7).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_08 :
    foldPrefix (iterPairs seed196Columns 3 8).1
      (iterPairs seed196Columns 3 8).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_09 :
    foldPrefix (iterPairs seed196Columns 3 9).1
      (iterPairs seed196Columns 3 9).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_10 :
    foldPrefix (iterPairs seed196Columns 3 10).1
      (iterPairs seed196Columns 3 10).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_11 :
    foldPrefix (iterPairs seed196Columns 3 11).1
      (iterPairs seed196Columns 3 11).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_12 :
    foldPrefix (iterPairs seed196Columns 3 12).1
      (iterPairs seed196Columns 3 12).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_13 :
    foldPrefix (iterPairs seed196Columns 3 13).1
      (iterPairs seed196Columns 3 13).2 ∈ startupFifteen := by
  decide

private theorem h10_startup_row_14 :
    foldPrefix (iterPairs seed196Columns 3 14).1
      (iterPairs seed196Columns 3 14).2 ∈ startupFifteen := by
  decide

private theorem startup_fifteen_checked :
    ∀ i : Fin 15,
      foldPrefix (iterPairs seed196Columns 3 i.val).1
        (iterPairs seed196Columns 3 i.val).2 ∈ startupFifteen := by
  intro i
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
  · simpa only [hi] using h10_startup_row_00
  · simpa only [hi] using h10_startup_row_01
  · simpa only [hi] using h10_startup_row_02
  · simpa only [hi] using h10_startup_row_03
  · simpa only [hi] using h10_startup_row_04
  · simpa only [hi] using h10_startup_row_05
  · simpa only [hi] using h10_startup_row_06
  · simpa only [hi] using h10_startup_row_07
  · simpa only [hi] using h10_startup_row_08
  · simpa only [hi] using h10_startup_row_09
  · simpa only [hi] using h10_startup_row_10
  · simpa only [hi] using h10_startup_row_11
  · simpa only [hi] using h10_startup_row_12
  · simpa only [hi] using h10_startup_row_13
  · simpa only [hi] using h10_startup_row_14

private theorem startup_fifteen_next (w : Word) (hw : w ∈ startupFifteen) :
    stepWord w ∈ startupFifteen ∨
      stepWord w =
        foldPrefix (iterPairs seed196Columns 3 15).1
          (iterPairs seed196Columns 3 15).2 := by
  simp only [startupFifteen, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

theorem tenth_domain_forward_closed (w : Word) (h : TenthHistoryDomain w) :
    TenthHistoryDomain (stepWord w) := by
  rcases h with hs | hh
  · rcases startup_fifteen_next w hs with hn | he
    · exact Or.inl hn
    · apply Or.inr
      rw [he]
      exact literal_history_after 10 15 (by decide)
  · exact Or.inr (history_forward_closed 10 w hh)

theorem tenth_domain_original_closed (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h : TenthHistoryDomain (foldPrefix L q)) :
    TenthHistoryDomain
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := tenth_domain_forward_closed (foldPrefix L q) h
  simpa only [P196.OriginalArithmeticGuard.stepWord_foldPrefix ha] using hs

theorem tenth_domain_literal_all_times (k : Nat) :
    TenthHistoryDomain
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) := by
  by_cases hk : 15 ≤ k
  · exact Or.inr (literal_history_after 10 k hk)
  · exact Or.inl (startup_fifteen_checked ⟨k, by omega⟩)

private theorem fibre_fifteen_startup_disjoint :
    fibre39.all (fun w => decide (w ∉ startupFifteen)) = true := by
  decide

theorem tenth_domain_fibre_singleton (w : Word) (hw : w ∈ fibre39) :
    TenthHistoryDomain w ↔ w = actualTarget := by
  constructor
  · rintro (hs | hh)
    · have hn : w ∉ startupFifteen :=
        of_decide_eq_true (List.all_eq_true.mp fibre_fifteen_startup_disjoint w hw)
      exact False.elim (hn hs)
    · exact (history_ten_fibre_iff w hw).mp hh
  · intro he
    exact Or.inr ((history_ten_fibre_iff w hw).mpr he)

theorem literal196_fibre_unique (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ fibre39) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = actualTarget :=
  (tenth_domain_fibre_singleton _ hw).mp (tenth_domain_literal_all_times k)

theorem canonical_fibre_unique
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 15 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ fibre39) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 = actualTarget :=
  (history_ten_fibre_iff _ hw).mp
    (canonical_history_after d q L 10 k hCan hRep hk)

#print axioms fibre_lengths
#print axioms third_image_fibre_mem
#print axioms survivor_has_third_history
#print axioms third_image_fibre_iff
#print axioms history_domain_fibre_iff
#print axioms literal196_fibre_restriction
#print axioms canonical_fibre_restriction

#print axioms mod_eleven_ready_step
#print axioms valid_predecessors_exact
#print axioms history_check_exact
#print axioms history_forward_closed
#print axioms history_original_forward_closed
#print axioms history_supplies_third
#print axioms actual_has_ten_history
#print axioms history_ten_fibre_iff
#print axioms canonical_history_after
#print axioms literal_history_after
#print axioms tenth_domain_original_closed
#print axioms tenth_domain_literal_all_times
#print axioms tenth_domain_fibre_singleton
#print axioms literal196_fibre_unique
#print axioms canonical_fibre_unique

end P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
