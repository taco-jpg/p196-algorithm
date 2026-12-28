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

def tableChunk13_0 : List Certificate := [
  ⟨[13], [13, 13, 13], ⟨[13, 7], none⟩, [
    .exchange [] ⟨[7], none⟩ false,
    .forward ⟨[4, 8, 8, 11], some 14⟩,
    .forward ⟨[8, 16, 17, 3], some 10⟩,
    .forward ⟨[17, 13, 15, 8], some 0⟩,
    .forward ⟨[8, 12, 10, 14, 8], none⟩,
    .forward ⟨[17, 5, 2, 9, 17], none⟩,
    .forward ⟨[8, 13, 7, 12, 7], some 16⟩,
    .forward ⟨[17, 6, 16, 4, 16], some 12⟩,
    .forward ⟨[8, 14, 13, 11, 11, 10], none⟩,
    .forward ⟨[17, 9, 8, 4, 4, 2], none⟩,
    .forward ⟨[8, 7, 18, 12, 8, 6], some 4⟩,
    .forward ⟨[16, 15, 17, 5, 17, 12], some 8⟩,
    .forward ⟨[7, 13, 14, 13, 13, 11, 11], none⟩,
    .forward ⟨[15, 7, 10, 8, 8, 4, 4], none⟩,
    .forward ⟨[6, 13, 8, 9, 16, 12, 8], some 8⟩,
    .forward ⟨[13, 6, 18, 9, 13, 5, 17], some 16⟩,
    .forward ⟨[4, 10, 15, 9, 4, 9, 13, 15], none⟩,
    .forward ⟨[9, 1, 11, 9, 10, 9, 7, 12], none⟩,
    .forward ⟨[18, 3, 3, 0, 1, 9, 16, 5], none⟩,
    .forward ⟨[9, 12, 6, 3, 1, 11, 6, 12], some 10⟩,
    .forward ⟨[10, 2, 9, 9, 4, 3, 8, 9, 4], none⟩,
    .forward ⟨[1, 3, 11, 18, 13, 7, 11, 17, 13], some 8⟩,
    .forward ⟨[2, 7, 3, 18, 7, 16, 3, 16, 7], some 18⟩,
    .forward ⟨[4, 14, 7, 16, 16, 12, 8, 12, 16], some 16⟩,
    .forward ⟨[9, 8, 16, 13, 14, 5, 18, 5, 14], some 14⟩,
    .forward ⟨[18, 17, 13, 8, 9, 12, 16, 12, 9], some 10⟩,
    .forward ⟨[9, 17, 12, 12, 18, 2, 10, 10, 3, 1], none⟩,
    .forward ⟨[10, 7, 11, 6, 12, 11, 3, 2, 4, 4], some 2⟩,
    .forward ⟨[1, 8, 9, 8, 9, 5, 5, 5, 6, 8, 6], none⟩]⟩,
  ⟨[13], [13, 13, 13, 13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 7, 8, 8, 8], none⟩,
    .forward ⟨[4, 11, 15, 16, 16], some 16⟩,
    .forward ⟨[9, 3, 12, 14, 14], some 14⟩,
    .forward ⟨[18, 7, 5, 10, 10], some 10⟩,
    .forward ⟨[9, 16, 12, 6, 2, 2], none⟩,
    .forward ⟨[10, 6, 10, 9, 8, 4], some 4⟩,
    .forward ⟨[1, 7, 7, 0, 18, 12, 8], none⟩,
    .forward ⟨[2, 14, 14, 1, 17, 5, 17], none⟩,
    .forward ⟨[5, 9, 9, 4, 14, 12, 15], none⟩,
    .forward ⟨[10, 18, 18, 9, 9, 6, 12], none⟩,
    .forward ⟨[1, 10, 18, 8, 9, 16, 9], some 6⟩,
    .forward ⟨[3, 1, 17, 18, 9, 12, 9], some 14⟩,
    .forward ⟨[6, 3, 15, 18, 0, 6, 0], some 10⟩,
    .forward ⟨[12, 7, 11, 17, 1, 12, 1], some 0⟩,
    .forward ⟨[3, 10, 9, 10, 9, 4, 4, 1], none⟩,
    .forward ⟨[7, 1, 0, 1, 9, 9, 8, 2], none⟩]⟩,
  ⟨[13], [13, 13, 13, 13, 13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 7, 8, 8, 8, 8], none⟩,
    .forward ⟨[4, 11, 15, 16, 16, 16], some 16⟩,
    .forward ⟨[9, 3, 12, 14, 14, 14], some 14⟩,
    .forward ⟨[18, 7, 5, 10, 10, 10], some 10⟩,
    .forward ⟨[9, 16, 12, 6, 2, 2, 2], none⟩,
    .forward ⟨[10, 6, 10, 9, 8, 4, 4], some 4⟩,
    .forward ⟨[1, 7, 7, 0, 18, 12, 8, 8], none⟩,
    .forward ⟨[2, 14, 14, 1, 17, 5, 17, 16], none⟩,
    .forward ⟨[5, 9, 9, 4, 14, 12, 15, 14], none⟩,
    .forward ⟨[10, 18, 18, 9, 9, 6, 12, 10], none⟩,
    .forward ⟨[1, 10, 18, 8, 9, 16, 9, 4], some 2⟩,
    .forward ⟨[3, 1, 17, 18, 9, 12, 9, 9], some 4⟩,
    .forward ⟨[6, 3, 15, 18, 0, 5, 9, 9], some 10⟩,
    .forward ⟨[12, 7, 11, 17, 1, 11, 9, 9], some 0⟩,
    .forward ⟨[3, 10, 9, 10, 9, 3, 1, 9, 10], none⟩,
    .forward ⟨[7, 1, 0, 1, 9, 7, 3, 9, 1], none⟩]⟩]

theorem verifiedChunk13_0 : (tableChunk13_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
