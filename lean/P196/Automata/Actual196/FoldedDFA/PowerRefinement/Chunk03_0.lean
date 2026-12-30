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

def tableChunk03_0 : List Certificate := [
  ⟨[3], [3, 3, 3], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[18, 6, 6, 7], some 0⟩,
    .forward ⟨[9, 15, 12, 13, 7], none⟩,
    .forward ⟨[10, 5, 9, 7, 11], some 14⟩,
    .forward ⟨[1, 6, 14, 16, 9, 7], none⟩,
    .forward ⟨[2, 13, 9, 13, 9, 15], none⟩,
    .forward ⟨[5, 7, 0, 8, 0, 12], none⟩,
    .forward ⟨[10, 14, 0, 16, 1, 5], none⟩,
    .forward ⟨[1, 6, 5, 7, 8, 6], some 10⟩,
    .forward ⟨[2, 12, 10, 14, 16, 13], some 0⟩,
    .forward ⟨[5, 5, 2, 10, 14, 7], some 2⟩,
    .forward ⟨[10, 10, 5, 1, 9, 15], some 4⟩,
    .forward ⟨[1, 2, 6, 6, 11, 5, 10], none⟩,
    .forward ⟨[2, 4, 12, 13, 2, 12, 1], none⟩,
    .forward ⟨[4, 9, 5, 7, 6, 4, 3], none⟩]⟩,
  ⟨[3], [3, 3, 3, 3], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[18, 6, 6, 6, 7], some 0⟩,
    .forward ⟨[9, 15, 12, 12, 13, 7], none⟩,
    .forward ⟨[10, 5, 9, 6, 7, 11], some 14⟩,
    .forward ⟨[1, 6, 14, 15, 13, 9, 7], none⟩,
    .forward ⟨[2, 13, 9, 12, 7, 9, 15], none⟩,
    .forward ⟨[5, 7, 0, 5, 16, 9, 11], none⟩,
    .forward ⟨[10, 14, 0, 11, 13, 0, 4], none⟩,
    .forward ⟨[1, 6, 5, 2, 6, 4, 4], some 8⟩]⟩]

theorem verifiedChunk03_0 : (tableChunk03_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
