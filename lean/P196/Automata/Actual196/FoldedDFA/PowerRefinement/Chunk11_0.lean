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

def tableChunk11_0 : List Certificate := [
  ⟨[11], [11, 11, 11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ false,
    .forward ⟨[9, 3, 4, 4], some 10⟩,
    .forward ⟨[18, 6, 8, 9], some 0⟩,
    .forward ⟨[9, 15, 14, 17, 9], none⟩,
    .forward ⟨[10, 5, 11, 13, 8], some 0⟩,
    .forward ⟨[1, 6, 7, 6, 12, 8], none⟩,
    .forward ⟨[2, 12, 14, 13, 4, 17], none⟩,
    .forward ⟨[5, 5, 10, 7, 10, 15], none⟩,
    .forward ⟨[10, 11, 0, 16, 1, 12], none⟩,
    .forward ⟨[1, 3, 2, 7, 8, 4], some 6⟩]⟩,
  ⟨[11, 11], [11, 11, 11], ⟨[4, 4, 9, 17, 11, 11], none⟩, [
    .exchange [4, 4, 9, 17] ⟨[], none⟩ false,
    .forward ⟨[8, 9, 9, 15, 4, 4, 4], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 8, 8], none⟩,
    .forward ⟨[8, 8, 0, 1, 0, 18, 16], some 16⟩,
    .forward ⟨[16, 16, 0, 2, 1, 17, 14], some 14⟩,
    .forward ⟨[7, 14, 7, 2, 3, 9, 13, 10], none⟩,
    .forward ⟨[15, 8, 15, 4, 7, 9, 7, 2], none⟩,
    .forward ⟨[6, 14, 14, 10, 11, 16, 16, 9], some 4⟩,
    .forward ⟨[13, 9, 10, 2, 4, 14, 13, 9], some 10⟩,
    .forward ⟨[4, 4, 1, 3, 6, 9, 9, 4, 1], none⟩]⟩]

theorem verifiedChunk11_0 : (tableChunk11_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
