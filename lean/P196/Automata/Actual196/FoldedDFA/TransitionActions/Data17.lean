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

def witnesses17 : List Certificate := [
  ⟨[17], [17, 17], ⟨[4, 4, 9, 17, 11, 11], none⟩, [
    .exchange [4, 4, 9] ⟨[11, 11], none⟩ false,
    .forward ⟨[8, 9, 9, 15, 16, 4, 4], none⟩,
    .forward ⟨[17, 9, 9, 11, 13, 9, 8], none⟩,
    .forward ⟨[8, 8, 0, 2, 6, 3, 18], some 16⟩,
    .forward ⟨[16, 16, 0, 4, 12, 7, 17], some 14⟩,
    .forward ⟨[7, 14, 7, 4, 7, 10, 15, 13], none⟩,
    .forward ⟨[15, 8, 15, 8, 15, 1, 12, 8], none⟩,
    .forward ⟨[6, 14, 14, 14, 14, 7, 4, 11], some 16⟩,
    .forward ⟨[13, 9, 10, 10, 9, 15, 9, 3], some 14⟩,
    .forward ⟨[4, 4, 1, 2, 1, 6, 5, 13, 8], none⟩,
    .forward ⟨[8, 8, 2, 4, 2, 12, 11, 6, 17], none⟩,
    .forward ⟨[16, 16, 4, 8, 5, 5, 3, 14, 15], none⟩,
    .forward ⟨[7, 14, 11, 12, 13, 10, 8, 8, 11], some 12⟩,
    .forward ⟨[15, 9, 4, 6, 8, 1, 17, 17, 3], some 6⟩,
    .forward ⟨[6, 5, 14, 10, 14, 9, 9, 16, 11, 9], none⟩,
    .forward ⟨[12, 11, 9, 2, 10, 0, 0, 14, 4, 0], none⟩,
    .forward ⟨[3, 5, 1, 12, 3, 1, 0, 5, 9, 4], some 0⟩,
    .forward ⟨[6, 10, 3, 4, 7, 2, 0, 10, 18, 8], some 0⟩,
    .forward ⟨[13, 0, 7, 8, 14, 4, 1, 1, 17, 17], some 0⟩,
    .forward ⟨[4, 4, 7, 15, 13, 9, 5, 2, 9, 16, 8], none⟩,
    .forward ⟨[8, 8, 15, 11, 7, 9, 11, 5, 9, 12, 17], none⟩,
    .forward ⟨[16, 17, 11, 3, 16, 9, 2, 12, 9, 5, 16], none⟩,
    .forward ⟨[7, 15, 10, 5, 10, 6, 12, 5, 2, 15, 12], some 14⟩,
    .forward ⟨[15, 11, 1, 12, 0, 14, 4, 11, 5, 11, 6], some 10⟩,
    .forward ⟨[6, 8, 3, 4, 3, 5, 9, 6, 7, 7, 8, 7], none⟩]⟩,
  ⟨[17], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true,
    .forward ⟨[8, 15, 7], none⟩,
    .forward ⟨[17, 10, 15], none⟩,
    .forward ⟨[8, 9, 7], some 12⟩,
    .forward ⟨[16, 18, 15], some 4⟩,
    .forward ⟨[7, 16, 15, 10], none⟩,
    .forward ⟨[15, 13, 12, 2], none⟩,
    .forward ⟨[6, 10, 7, 5], some 4⟩,
    .forward ⟨[13, 0, 15, 10], some 8⟩,
    .forward ⟨[4, 4, 6, 7, 9], none⟩]⟩]

theorem verified17 : witnesses17.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
