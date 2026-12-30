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

def tableChunk05_0 : List Certificate := [
  ⟨[5], [5, 5, 5, 5, 5, 5], ⟨[6, 5, 13, 12, 10, 4, 7, 4, 1], none⟩, [
    .exchange [6] ⟨[13, 12, 10, 4, 7, 4, 1], none⟩ false,
    .forward ⟨[12, 10, 10, 10, 10, 10, 11, 7, 6, 1, 9, 14, 8, 2], none⟩,
    .forward ⟨[3, 4, 2, 2, 2, 2, 3, 9, 13, 7, 11, 4, 13, 10], some 4⟩,
    .forward ⟨[6, 8, 4, 4, 4, 4, 7, 9, 6, 16, 2, 10, 7, 1], some 10⟩,
    .forward ⟨[12, 16, 8, 8, 8, 8, 14, 18, 13, 12, 6, 0, 15, 3], some 0⟩,
    .forward ⟨[3, 10, 15, 16, 16, 16, 13, 14, 13, 7, 9, 6, 6, 9, 3], none⟩,
    .forward ⟨[7, 1, 12, 14, 14, 14, 8, 10, 7, 15, 18, 12, 12, 18, 6], none⟩,
    .forward ⟨[14, 3, 5, 10, 10, 9, 18, 0, 16, 11, 18, 6, 6, 17, 13], none⟩,
    .forward ⟨[5, 8, 8, 6, 2, 1, 9, 9, 7, 9, 11, 15, 12, 14, 12], some 8⟩,
    .forward ⟨[10, 16, 16, 12, 4, 2, 18, 18, 15, 9, 3, 12, 6, 10, 5], some 18⟩,
    .forward ⟨[1, 8, 14, 10, 7, 6, 11, 18, 15, 5, 13, 6, 9, 7, 6, 14], none⟩,
    .forward ⟨[2, 17, 9, 1, 15, 13, 3, 18, 11, 12, 6, 13, 18, 14, 13, 9], none⟩,
    .forward ⟨[5, 14, 9, 4, 11, 7, 8, 17, 4, 5, 14, 7, 18, 10, 8, 0], none⟩,
    .forward ⟨[11, 8, 9, 10, 2, 15, 17, 14, 9, 11, 8, 16, 17, 1, 17, 0], none⟩,
    .forward ⟨[2, 10, 18, 0, 3, 8, 14, 13, 5, 2, 10, 15, 15, 9, 9, 8], some 0⟩,
    .forward ⟨[5, 1, 17, 1, 6, 17, 9, 7, 11, 5, 1, 12, 11, 9, 9, 17], some 0⟩,
    .forward ⟨[10, 3, 14, 3, 13, 14, 9, 16, 2, 11, 3, 5, 4, 0, 0, 15], some 2⟩,
    .forward ⟨[1, 4, 8, 8, 7, 9, 5, 7, 9, 4, 5, 8, 9, 4, 0, 6, 8], none⟩]⟩]

theorem verifiedChunk05_0 : (tableChunk05_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
