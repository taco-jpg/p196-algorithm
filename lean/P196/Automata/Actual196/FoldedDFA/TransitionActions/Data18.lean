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

def witnesses18 : List Certificate := [
  ⟨[18], [18, 18], ⟨[8, 8, 0, 1, 0, 18], some 16⟩, [
    .exchange [8, 8, 0, 1, 0] ⟨[], some 16⟩ false,
    .forward ⟨[16, 16, 0, 2, 1, 17, 18], some 14⟩,
    .forward ⟨[7, 14, 7, 2, 3, 9, 17, 14], none⟩,
    .forward ⟨[15, 8, 15, 4, 7, 9, 15, 10], none⟩,
    .forward ⟨[6, 14, 14, 10, 11, 17, 5, 7], some 2⟩,
    .forward ⟨[13, 9, 10, 2, 4, 15, 11, 14], some 4⟩,
    .forward ⟨[4, 4, 1, 3, 6, 10, 8, 7, 9], none⟩,
    .forward ⟨[8, 8, 2, 6, 13, 0, 17, 14, 18], none⟩,
    .forward ⟨[16, 16, 4, 13, 6, 2, 15, 10, 18], none⟩,
    .forward ⟨[7, 14, 11, 8, 10, 8, 8, 7, 10], some 18⟩,
    .forward ⟨[15, 9, 3, 18, 0, 17, 16, 15, 1], some 18⟩,
    .forward ⟨[6, 5, 13, 12, 9, 8, 15, 13, 7, 10], none⟩,
    .forward ⟨[12, 11, 7, 5, 9, 18, 11, 7, 16, 1], none⟩,
    .forward ⟨[3, 5, 9, 12, 15, 8, 11, 9, 14, 8], some 2⟩,
    .forward ⟨[6, 11, 9, 5, 11, 18, 3, 0, 9, 17], some 4⟩,
    .forward ⟨[13, 2, 9, 12, 3, 17, 7, 1, 9, 14], some 10⟩,
    .forward ⟨[4, 6, 12, 2, 6, 11, 15, 8, 11, 4, 6], none⟩,
    .forward ⟨[8, 13, 4, 5, 13, 3, 11, 18, 2, 9, 12], none⟩,
    .forward ⟨[17, 6, 9, 11, 6, 8, 3, 17, 6, 9, 5], none⟩,
    .forward ⟨[8, 14, 16, 1, 8, 14, 11, 11, 14, 15, 14], some 10⟩,
    .forward ⟨[17, 9, 13, 3, 17, 9, 4, 4, 10, 12, 10], some 2⟩,
    .forward ⟨[8, 8, 4, 7, 11, 7, 14, 8, 5, 4, 4, 3], none⟩,
    .forward ⟨[16, 16, 8, 15, 2, 16, 8, 17, 10, 8, 8, 6], none⟩,
    .forward ⟨[7, 14, 15, 14, 8, 9, 15, 16, 9, 9, 16, 14], some 12⟩,
    .forward ⟨[15, 9, 12, 9, 18, 9, 11, 14, 0, 0, 14, 10], some 6⟩,
    .forward ⟨[6, 6, 3, 3, 9, 9, 2, 7, 5, 0, 5, 6, 7], none⟩]⟩]

theorem verified18 : witnesses18.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
