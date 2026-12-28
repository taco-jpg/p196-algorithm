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

def tableChunk01_0 : List Certificate := [
  ⟨[1], [1, 1, 1], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [16, 18, 14] ⟨[], some 0⟩ false,
    .forward ⟨[7, 16, 14, 6, 2, 2, 1], none⟩,
    .forward ⟨[15, 13, 9, 13, 4, 4, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 8, 8, 6], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 16, 16, 12], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 15, 14, 10, 11], none⟩,
    .forward ⟨[8, 9, 9, 15, 12, 10, 2, 4], none⟩,
    .forward ⟨[17, 9, 9, 11, 6, 1, 5, 8], none⟩,
    .forward ⟨[8, 8, 0, 2, 8, 7, 6, 13], some 16⟩,
    .forward ⟨[16, 16, 0, 4, 16, 14, 13, 7], some 14⟩,
    .forward ⟨[7, 14, 7, 4, 11, 12, 9, 11, 12], none⟩,
    .forward ⟨[15, 8, 15, 9, 3, 6, 0, 4, 6], none⟩,
    .forward ⟨[6, 14, 14, 5, 13, 9, 6, 4, 10], some 12⟩,
    .forward ⟨[13, 9, 9, 12, 6, 9, 13, 9, 1], some 6⟩,
    .forward ⟨[4, 4, 0, 3, 9, 16, 3, 3, 11, 7], none⟩,
    .forward ⟨[8, 8, 0, 7, 9, 12, 7, 7, 2, 15], none⟩,
    .forward ⟨[16, 16, 0, 15, 9, 4, 15, 14, 5, 11], none⟩,
    .forward ⟨[7, 14, 7, 6, 5, 14, 10, 11, 10, 7], some 4⟩,
    .forward ⟨[15, 8, 15, 12, 11, 9, 2, 4, 1, 15], some 8⟩,
    .forward ⟨[6, 14, 14, 9, 5, 1, 12, 6, 5, 7, 14], none⟩,
    .forward ⟨[13, 9, 9, 9, 11, 3, 4, 13, 10, 15, 9], none⟩,
    .forward ⟨[4, 4, 0, 0, 2, 5, 7, 8, 5, 7, 6], some 0⟩]⟩,
  ⟨[1], [1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2, 2, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2, 2, 2, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2], some 2⟩]⟩,
  ⟨[1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2], some 2⟩]⟩]

theorem verifiedChunk01_0 : (tableChunk01_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
