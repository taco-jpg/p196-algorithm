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

def tableChunk17_0 : List Certificate := [
  ⟨[17], [17, 17, 17], ⟨[17, 4, 18, 2, 17, 8, 13, 6, 3, 16, 17, 3, 18], none⟩, [
    .exchange [17, 4, 18, 2, 17, 8, 13, 6, 3, 16] ⟨[3, 18], none⟩ false,
    .forward ⟨[8, 12, 13, 11, 10, 16, 12, 10, 9, 10, 15, 16, 16, 11, 12], some 18⟩,
    .forward ⟨[17, 5, 8, 4, 2, 14, 6, 2, 0, 2, 12, 14, 14, 4, 6], some 18⟩,
    .forward ⟨[8, 13, 13, 12, 6, 7, 11, 8, 2, 2, 5, 8, 10, 9, 10, 15], none⟩,
    .forward ⟨[17, 7, 8, 5, 13, 15, 2, 17, 4, 4, 10, 17, 1, 0, 2, 12], none⟩,
    .forward ⟨[8, 15, 15, 13, 9, 10, 8, 10, 12, 8, 5, 9, 9, 1, 2, 5], some 6⟩,
    .forward ⟨[17, 11, 12, 8, 0, 1, 18, 1, 5, 17, 10, 18, 18, 2, 4, 10], some 12⟩,
    .forward ⟨[8, 10, 5, 11, 8, 1, 10, 10, 6, 13, 9, 10, 18, 11, 6, 5, 4], none⟩,
    .forward ⟨[17, 0, 12, 2, 17, 3, 1, 1, 14, 7, 0, 2, 18, 3, 13, 10, 8], none⟩,
    .forward ⟨[8, 8, 3, 5, 10, 11, 4, 2, 6, 12, 7, 2, 11, 12, 7, 5, 9], some 16⟩,
    .forward ⟨[16, 16, 6, 11, 1, 3, 9, 4, 13, 4, 15, 5, 3, 5, 15, 11, 9], some 12⟩,
    .forward ⟨[7, 14, 13, 8, 3, 4, 12, 13, 8, 8, 10, 11, 8, 8, 11, 8, 2, 3], none⟩,
    .forward ⟨[15, 9, 7, 17, 6, 9, 5, 7, 17, 17, 1, 3, 17, 17, 2, 17, 4, 6], none⟩,
    .forward ⟨[6, 5, 17, 15, 14, 15, 14, 12, 15, 16, 9, 4, 11, 16, 10, 10, 12, 10], some 12⟩,
    .forward ⟨[12, 11, 15, 12, 10, 12, 10, 6, 12, 13, 9, 10, 3, 14, 2, 2, 6, 2], some 6⟩,
    .forward ⟨[3, 5, 8, 9, 4, 4, 4, 7, 9, 7, 4, 1, 4, 8, 7, 4, 8, 8, 8], none⟩]⟩,
  ⟨[17], [17, 17, 17, 17], ⟨[17, 4, 18, 2, 17, 8, 13, 6, 3, 16, 17, 3, 18], none⟩, [
    .exchange [17, 4, 18, 2, 17, 8, 13, 6, 3, 16] ⟨[3, 18], none⟩ false,
    .forward ⟨[8, 12, 13, 11, 10, 16, 12, 10, 9, 10, 15, 16, 16, 16, 11, 12], some 18⟩,
    .forward ⟨[17, 5, 8, 4, 2, 14, 6, 2, 0, 2, 12, 14, 14, 14, 4, 6], some 18⟩,
    .forward ⟨[8, 13, 13, 12, 6, 7, 11, 8, 2, 2, 5, 8, 10, 10, 9, 10, 15], none⟩,
    .forward ⟨[17, 7, 8, 5, 13, 15, 2, 17, 4, 4, 10, 17, 1, 2, 0, 2, 12], none⟩,
    .forward ⟨[8, 15, 15, 13, 9, 10, 8, 10, 12, 8, 5, 9, 9, 3, 2, 2, 5], some 6⟩,
    .forward ⟨[17, 11, 12, 8, 0, 1, 18, 1, 5, 17, 10, 18, 18, 6, 4, 4, 10], some 12⟩,
    .forward ⟨[8, 10, 5, 11, 8, 1, 10, 10, 6, 13, 9, 10, 18, 15, 10, 8, 5, 4], none⟩,
    .forward ⟨[17, 0, 12, 2, 17, 3, 1, 1, 14, 7, 0, 2, 18, 12, 1, 17, 10, 8], none⟩,
    .forward ⟨[8, 8, 3, 5, 10, 11, 4, 2, 6, 12, 7, 2, 11, 12, 4, 9, 9, 9], some 16⟩,
    .forward ⟨[16, 16, 6, 11, 1, 3, 9, 4, 13, 4, 15, 5, 3, 5, 10, 9, 9, 9], some 12⟩,
    .forward ⟨[7, 14, 13, 8, 3, 4, 12, 13, 8, 8, 10, 11, 8, 8, 6, 1, 0, 0, 3], none⟩,
    .forward ⟨[15, 9, 7, 17, 6, 9, 5, 7, 17, 17, 1, 3, 17, 16, 12, 2, 0, 0, 6], none⟩,
    .forward ⟨[6, 5, 17, 15, 14, 15, 14, 12, 15, 16, 9, 4, 11, 15, 10, 5, 2, 0, 6], some 12⟩,
    .forward ⟨[12, 11, 15, 12, 10, 12, 10, 6, 12, 13, 9, 10, 3, 12, 1, 11, 4, 0, 13], some 4⟩,
    .forward ⟨[3, 5, 8, 9, 4, 4, 4, 7, 9, 7, 4, 1, 4, 6, 4, 3, 6, 4, 4, 8], none⟩]⟩]

theorem verifiedChunk17_0 : (tableChunk17_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
