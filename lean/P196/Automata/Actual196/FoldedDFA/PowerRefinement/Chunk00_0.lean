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

def tableChunk00_0 : List Certificate := [
  ⟨[0], [0, 0, 0, 0, 0], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11] ⟨[15, 8], none⟩ false,
    .forward ⟨[2, 2, 0, 0, 0, 0, 6, 14], some 16⟩,
    .forward ⟨[4, 4, 0, 0, 0, 0, 13, 9], some 14⟩,
    .forward ⟨[8, 8, 0, 0, 0, 1, 7, 0], some 10⟩,
    .forward ⟨[16, 16, 0, 0, 0, 2, 14, 1], some 0⟩,
    .forward ⟨[7, 14, 7, 0, 0, 2, 7, 6, 1], none⟩,
    .forward ⟨[15, 8, 15, 0, 0, 4, 14, 12, 2], none⟩,
    .forward ⟨[6, 14, 14, 6, 0, 4, 9, 8, 5], some 4⟩,
    .forward ⟨[13, 9, 9, 13, 0, 8, 18, 16, 10], some 8⟩,
    .forward ⟨[4, 4, 0, 4, 4, 8, 17, 16, 8, 9], none⟩,
    .forward ⟨[8, 8, 0, 8, 8, 17, 15, 13, 17, 18], none⟩,
    .forward ⟨[16, 16, 0, 16, 17, 15, 12, 8, 16, 18], none⟩,
    .forward ⟨[7, 14, 7, 7, 15, 14, 9, 11, 15, 16], some 18⟩,
    .forward ⟨[15, 8, 15, 15, 11, 10, 0, 4, 12, 14], some 18⟩,
    .forward ⟨[6, 14, 14, 12, 8, 3, 1, 4, 7, 8, 14], none⟩,
    .forward ⟨[13, 9, 10, 5, 17, 6, 2, 8, 14, 17, 9], none⟩,
    .forward ⟨[4, 4, 1, 6, 13, 14, 8, 10, 13, 13, 8], some 0⟩,
    .forward ⟨[8, 8, 2, 13, 7, 9, 18, 1, 8, 7, 17], some 0⟩,
    .forward ⟨[16, 16, 5, 6, 16, 9, 16, 3, 16, 15, 14], some 2⟩,
    .forward ⟨[7, 14, 12, 11, 13, 7, 7, 10, 10, 13, 11, 7], none⟩,
    .forward ⟨[15, 9, 6, 4, 7, 15, 15, 1, 2, 8, 3, 15], none⟩,
    .forward ⟨[6, 5, 16, 10, 11, 13, 12, 7, 3, 10, 11, 9], some 12⟩,
    .forward ⟨[12, 11, 13, 2, 4, 8, 5, 15, 7, 1, 4, 0], some 6⟩,
    .forward ⟨[3, 5, 6, 6, 6, 12, 13, 11, 13, 8, 5, 4, 6], none⟩,
    .forward ⟨[6, 10, 12, 12, 13, 5, 8, 4, 7, 17, 10, 8, 12], none⟩,
    .forward ⟨[13, 1, 6, 6, 7, 11, 16, 8, 15, 15, 1, 18, 5], none⟩,
    .forward ⟨[4, 5, 7, 12, 13, 9, 9, 15, 14, 12, 7, 10, 14], some 10⟩,
    .forward ⟨[8, 10, 15, 5, 8, 0, 0, 12, 10, 5, 16, 1, 10], some 2⟩,
    .forward ⟨[17, 1, 11, 11, 16, 0, 1, 5, 1, 12, 12, 4, 0], some 6⟩,
    .forward ⟨[8, 9, 3, 4, 9, 7, 1, 6, 6, 4, 6, 7, 4, 6], none⟩]⟩]

theorem verifiedChunk00_0 : (tableChunk00_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
