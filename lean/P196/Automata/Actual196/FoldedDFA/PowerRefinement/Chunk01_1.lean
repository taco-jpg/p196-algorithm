import P196.Automata.Actual196.FoldedDFA.TransitionActions.Core

/-! Generated witness data for the tested powers of letter actions. -/
namespace Fusion196.PowerRefinement
open Fusion196.TransitionActions Fusion196.LocalCounts
open Agent104.DFASafety Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tableChunk01_1 : List Certificate := [
  ⟨[1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], some 2⟩]⟩]

theorem verifiedChunk01_1 : (tableChunk01_1.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
