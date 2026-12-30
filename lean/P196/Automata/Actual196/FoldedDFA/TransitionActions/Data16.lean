import P196.Automata.Actual196.FoldedDFA.TransitionActions.Core

/-! Generated certificates for the stated transition-action inequalities. -/
namespace Fusion196.TransitionActions
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
open Fusion196.LocalCounts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def witnesses16 : List Certificate := [
  ⟨[16], [16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 5, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [17], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7] ⟨[14, 6, 1], none⟩ false,
    .forward ⟨[15, 15, 9, 13, 2], none⟩,
    .forward ⟨[6, 12, 6, 4, 6], some 4⟩,
    .forward ⟨[13, 4, 13, 8, 12], some 8⟩,
    .forward ⟨[4, 8, 8, 12, 11, 11], none⟩,
    .forward ⟨[8, 16, 17, 5, 4, 4], none⟩,
    .forward ⟨[17, 13, 15, 11, 8, 8], none⟩,
    .forward ⟨[8, 12, 10, 8, 10, 16], some 16⟩,
    .forward ⟨[17, 5, 1, 18, 1, 14], some 14⟩,
    .forward ⟨[8, 13, 6, 10, 10, 6, 10], none⟩,
    .forward ⟨[17, 6, 14, 1, 1, 14, 1], none⟩,
    .forward ⟨[8, 14, 11, 6, 2, 6, 6], some 2⟩,
    .forward ⟨[17, 9, 3, 13, 4, 12, 12], some 4⟩,
    .forward ⟨[8, 7, 13, 7, 8, 7, 6, 7], none⟩,
    .forward ⟨[16, 15, 6, 15, 16, 14, 12, 14], none⟩,
    .forward ⟨[7, 13, 12, 12, 13, 12, 8, 8], some 10⟩,
    .forward ⟨[15, 7, 6, 6, 8, 5, 17, 17], some 0⟩,
    .forward ⟨[6, 13, 13, 12, 14, 13, 13, 16, 8], none⟩,
    .forward ⟨[13, 7, 8, 6, 10, 8, 8, 13, 17], none⟩,
    .forward ⟨[4, 11, 15, 14, 7, 9, 16, 12, 12], some 16⟩,
    .forward ⟨[9, 3, 12, 9, 16, 9, 13, 6, 6], some 14⟩,
    .forward ⟨[18, 7, 5, 0, 14, 0, 7, 13, 13], some 8⟩,
    .forward ⟨[9, 16, 12, 5, 5, 5, 7, 11, 8, 12], none⟩,
    .forward ⟨[10, 6, 10, 8, 10, 10, 12, 9, 10, 11], some 6⟩,
    .forward ⟨[1, 7, 7, 9, 9, 2, 4, 3, 1, 3, 8], none⟩]⟩,
  ⟨[16], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true,
    .forward ⟨[7, 14, 7], none⟩,
    .forward ⟨[15, 8, 15], none⟩,
    .forward ⟨[6, 14, 14], some 12⟩,
    .forward ⟨[13, 9, 10], some 6⟩,
    .forward ⟨[4, 4, 1, 7], none⟩]⟩]

theorem verified16 : witnesses16.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
