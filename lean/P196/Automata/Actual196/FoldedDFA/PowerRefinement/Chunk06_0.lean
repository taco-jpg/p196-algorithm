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

def tableChunk06_0 : List Certificate := [
  ⟨[6], [6, 6, 6, 6], ⟨[2, 2, 6, 14], some 16⟩, [
    .exchange [2, 2] ⟨[14], some 16⟩ false,
    .forward ⟨[4, 4, 12, 12, 12, 13, 9], some 14⟩,
    .forward ⟨[8, 9, 5, 6, 6, 8, 0], some 10⟩,
    .forward ⟨[16, 18, 10, 12, 12, 16, 1], some 0⟩,
    .forward ⟨[7, 16, 10, 4, 6, 10, 8, 1], none⟩,
    .forward ⟨[15, 13, 1, 9, 13, 0, 17, 2], none⟩,
    .forward ⟨[6, 10, 5, 11, 3, 4, 8, 10], some 4⟩,
    .forward ⟨[13, 0, 12, 2, 7, 8, 17, 0], some 10⟩,
    .forward ⟨[4, 4, 3, 5, 9, 15, 16, 8, 1], none⟩,
    .forward ⟨[8, 8, 6, 11, 9, 11, 13, 17, 2], none⟩,
    .forward ⟨[16, 16, 13, 3, 0, 4, 8, 15, 5], none⟩,
    .forward ⟨[7, 14, 11, 7, 3, 4, 12, 14, 11], some 10⟩,
    .forward ⟨[15, 9, 3, 15, 6, 9, 5, 10, 4], some 2⟩,
    .forward ⟨[6, 5, 13, 9, 12, 15, 14, 6, 5, 6], none⟩,
    .forward ⟨[12, 11, 7, 0, 6, 12, 9, 13, 10, 12], none⟩,
    .forward ⟨[3, 5, 9, 7, 6, 9, 3, 4, 5, 4], some 6⟩]⟩,
  ⟨[6], [6, 6, 6, 6, 6, 6], ⟨[17, 1, 7, 16, 9, 6, 3, 9, 6, 10, 8, 16, 3, 12, 11, 15, 2], some 6⟩, [
    .exchange [17, 1, 7, 16, 9] ⟨[3, 9, 6, 10, 8, 16, 3, 12, 11, 15, 2], some 6⟩ false,
    .forward ⟨[8, 9, 8, 14, 6, 16, 12, 12, 12, 12, 12, 9, 12, 15, 7, 9, 15, 10, 6, 5, 8, 8, 8], none⟩,
    .forward ⟨[16, 18, 17, 8, 14, 13, 6, 6, 6, 6, 6, 0, 6, 11, 16, 9, 11, 1, 13, 10, 16, 16, 16], none⟩,
    .forward ⟨[7, 16, 17, 16, 13, 9, 10, 12, 12, 12, 12, 6, 6, 8, 9, 7, 2, 3, 5, 5, 8, 14, 14], some 14⟩,
    .forward ⟨[15, 13, 16, 14, 8, 0, 2, 6, 6, 6, 5, 13, 12, 16, 18, 14, 4, 6, 10, 10, 17, 9, 10], some 10⟩,
    .forward ⟨[6, 10, 11, 12, 13, 8, 2, 8, 12, 12, 11, 9, 7, 10, 16, 14, 9, 10, 7, 2, 9, 8, 1, 2], none⟩,
    .forward ⟨[13, 1, 4, 6, 7, 17, 4, 17, 5, 6, 3, 9, 16, 1, 14, 10, 0, 1, 15, 4, 18, 16, 2, 4], none⟩,
    .forward ⟨[4, 5, 5, 10, 13, 15, 12, 12, 13, 11, 9, 13, 6, 8, 6, 6, 1, 1, 7, 10, 13, 16, 9, 6], some 8⟩,
    .forward ⟨[8, 10, 11, 1, 8, 12, 6, 6, 8, 4, 0, 7, 13, 16, 12, 12, 2, 2, 15, 1, 8, 13, 9, 13], some 16⟩,
    .forward ⟨[17, 1, 3, 3, 17, 4, 13, 12, 16, 8, 0, 15, 7, 14, 6, 5, 5, 5, 10, 3, 17, 7, 0, 8], some 14⟩,
    .forward ⟨[8, 9, 4, 6, 11, 12, 8, 7, 10, 15, 8, 6, 13, 12, 11, 11, 10, 10, 6, 4, 11, 15, 7, 8, 13], none⟩,
    .forward ⟨[16, 18, 8, 13, 3, 5, 17, 15, 1, 11, 17, 13, 7, 6, 4, 4, 2, 1, 13, 9, 3, 11, 15, 17, 7], none⟩,
    .forward ⟨[7, 16, 17, 12, 7, 8, 13, 14, 7, 3, 10, 12, 11, 13, 10, 8, 6, 3, 5, 3, 13, 5, 8, 14, 15], some 14⟩,
    .forward ⟨[15, 13, 16, 5, 15, 17, 7, 9, 15, 7, 1, 6, 4, 8, 1, 17, 12, 6, 10, 7, 6, 11, 17, 9, 12], some 10⟩,
    .forward ⟨[6, 10, 11, 12, 11, 14, 15, 17, 5, 13, 8, 7, 10, 12, 9, 9, 11, 9, 7, 8, 13, 8, 10, 8, 3, 4], none⟩,
    .forward ⟨[13, 1, 4, 6, 4, 10, 12, 15, 12, 6, 17, 15, 1, 6, 0, 0, 3, 9, 15, 17, 6, 18, 0, 17, 6, 8], none⟩,
    .forward ⟨[4, 5, 5, 10, 10, 5, 4, 9, 9, 9, 14, 14, 7, 7, 6, 0, 3, 13, 5, 14, 14, 15, 9, 8, 14, 14], some 16⟩,
    .forward ⟨[8, 10, 11, 1, 1, 11, 9, 9, 9, 9, 9, 9, 15, 14, 12, 0, 7, 6, 12, 9, 10, 11, 9, 18, 9, 10], some 14⟩,
    .forward ⟨[17, 1, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 12, 10, 5, 1, 14, 13, 5, 0, 2, 4, 0, 18, 0, 2], some 10⟩,
    .forward ⟨[8, 9, 4, 6, 6, 6, 3, 0, 0, 0, 0, 0, 3, 4, 6, 6, 6, 9, 9, 5, 2, 6, 4, 9, 9, 2, 3], none⟩]⟩]

theorem verifiedChunk06_0 : (tableChunk06_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
