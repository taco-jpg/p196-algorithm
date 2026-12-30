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

def tableChunk07_0 : List Certificate := [
  ⟨[7], [7, 7, 7], ⟨[13, 7], none⟩, [
    .exchange [13] ⟨[], none⟩ false,
    .forward ⟨[4, 11, 14, 14], some 14⟩,
    .forward ⟨[9, 3, 10, 10], some 10⟩,
    .forward ⟨[18, 7, 1, 2], some 2⟩,
    .forward ⟨[9, 16, 8, 3, 4], none⟩,
    .forward ⟨[10, 6, 15, 11, 7], some 8⟩,
    .forward ⟨[1, 7, 12, 8, 9, 15], none⟩,
    .forward ⟨[2, 15, 4, 18, 9, 11], none⟩,
    .forward ⟨[5, 10, 10, 17, 0, 4], none⟩,
    .forward ⟨[11, 1, 2, 15, 1, 8], none⟩,
    .forward ⟨[2, 3, 3, 8, 7, 9], some 16⟩,
    .forward ⟨[4, 6, 6, 16, 15, 9], some 12⟩,
    .forward ⟨[8, 12, 13, 13, 12, 0], some 6⟩,
    .forward ⟨[17, 5, 8, 8, 5, 1], some 12⟩,
    .forward ⟨[8, 13, 13, 16, 13, 6, 4], none⟩,
    .forward ⟨[17, 7, 8, 14, 7, 13, 8], none⟩,
    .forward ⟨[8, 15, 15, 13, 12, 11, 12], some 16⟩,
    .forward ⟨[17, 11, 12, 8, 6, 4, 6], some 14⟩,
    .forward ⟨[8, 10, 5, 11, 14, 10, 10, 11], none⟩,
    .forward ⟨[17, 0, 12, 3, 10, 2, 2, 4], none⟩,
    .forward ⟨[8, 8, 3, 6, 4, 3, 4, 6], some 8⟩]⟩,
  ⟨[7], [7, 7, 7, 7], ⟨[18, 7], some 0⟩, [
    .exchange [18] ⟨[], some 0⟩ false,
    .forward ⟨[9, 16, 14, 14, 14, 7], none⟩,
    .forward ⟨[10, 6, 12, 10, 10, 12], some 14⟩,
    .forward ⟨[1, 7, 9, 4, 2, 4, 8], none⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[14, 14, 14, 14, 15], some 16⟩,
    .forward ⟨[5, 10, 10, 10, 11, 13], none⟩,
    .forward ⟨[11, 1, 2, 2, 4, 8], none⟩,
    .forward ⟨[2, 3, 3, 4, 6, 12], some 16⟩,
    .forward ⟨[4, 6, 6, 8, 13, 5], some 14⟩,
    .forward ⟨[8, 12, 12, 17, 6, 12], some 8⟩,
    .forward ⟨[17, 5, 6, 15, 14, 4], some 18⟩,
    .forward ⟨[8, 13, 11, 12, 11, 9, 13], none⟩,
    .forward ⟨[17, 7, 4, 6, 4, 0, 8], none⟩,
    .forward ⟨[8, 15, 11, 10, 10, 4, 8], some 16⟩,
    .forward ⟨[17, 11, 4, 2, 1, 9, 17], some 12⟩,
    .forward ⟨[8, 10, 6, 6, 3, 11, 7, 11], none⟩,
    .forward ⟨[17, 0, 13, 12, 7, 2, 16, 3], none⟩,
    .forward ⟨[8, 8, 4, 7, 10, 9, 9, 10], some 6⟩,
    .forward ⟨[16, 16, 8, 15, 1, 0, 0, 1], some 14⟩,
    .forward ⟨[7, 14, 15, 14, 7, 1, 0, 1, 6], none⟩,
    .forward ⟨[15, 9, 12, 9, 15, 2, 0, 2, 12], none⟩,
    .forward ⟨[6, 6, 3, 3, 6, 8, 2, 2, 5], some 6⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7, 7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[14, 14, 14, 14, 14, 15], some 16⟩,
    .forward ⟨[5, 10, 10, 10, 10, 11, 13], none⟩,
    .forward ⟨[11, 1, 2, 2, 2, 4, 8], none⟩,
    .forward ⟨[2, 3, 3, 4, 4, 6, 12], some 16⟩,
    .forward ⟨[4, 6, 6, 8, 8, 13, 5], some 14⟩,
    .forward ⟨[8, 12, 12, 16, 17, 6, 12], some 8⟩,
    .forward ⟨[17, 5, 6, 14, 15, 14, 4], some 18⟩,
    .forward ⟨[8, 13, 11, 11, 11, 11, 9, 13], none⟩,
    .forward ⟨[17, 7, 4, 4, 4, 4, 0, 8], none⟩,
    .forward ⟨[8, 15, 11, 8, 8, 8, 4, 8], some 16⟩,
    .forward ⟨[17, 11, 3, 17, 16, 16, 8, 17], some 12⟩,
    .forward ⟨[8, 10, 5, 11, 15, 14, 15, 16, 11], none⟩,
    .forward ⟨[17, 0, 12, 3, 12, 10, 12, 14, 4], none⟩,
    .forward ⟨[8, 8, 3, 6, 6, 4, 4, 8, 9], some 8⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7, 7, 7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[14, 14, 14, 14, 14, 14, 15], some 16⟩,
    .forward ⟨[5, 10, 10, 10, 10, 10, 11, 13], none⟩,
    .forward ⟨[11, 1, 2, 2, 2, 2, 4, 8], none⟩,
    .forward ⟨[2, 3, 3, 4, 4, 4, 6, 12], some 16⟩,
    .forward ⟨[4, 6, 6, 8, 8, 8, 13, 5], some 14⟩,
    .forward ⟨[8, 12, 12, 16, 16, 17, 6, 12], some 8⟩,
    .forward ⟨[17, 5, 6, 14, 14, 15, 14, 4], some 18⟩,
    .forward ⟨[8, 13, 11, 11, 10, 11, 11, 9, 13], none⟩,
    .forward ⟨[17, 7, 4, 4, 2, 4, 4, 0, 8], none⟩,
    .forward ⟨[8, 15, 11, 8, 6, 6, 8, 4, 8], some 16⟩,
    .forward ⟨[17, 11, 3, 17, 12, 12, 16, 8, 17], some 12⟩,
    .forward ⟨[8, 10, 5, 11, 11, 6, 10, 15, 16, 11], none⟩,
    .forward ⟨[17, 0, 12, 3, 3, 14, 1, 12, 14, 4], none⟩,
    .forward ⟨[8, 8, 3, 6, 6, 8, 6, 4, 8, 9], some 8⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7, 7, 7, 7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[14, 14, 14, 14, 14, 14, 14, 15], some 16⟩,
    .forward ⟨[5, 10, 10, 10, 10, 10, 10, 11, 13], none⟩,
    .forward ⟨[11, 1, 2, 2, 2, 2, 2, 4, 8], none⟩,
    .forward ⟨[2, 3, 3, 4, 4, 4, 4, 6, 12], some 16⟩,
    .forward ⟨[4, 6, 6, 8, 8, 8, 8, 13, 5], some 14⟩,
    .forward ⟨[8, 12, 12, 16, 16, 16, 17, 6, 12], some 8⟩,
    .forward ⟨[17, 5, 6, 14, 14, 14, 15, 14, 4], some 18⟩,
    .forward ⟨[8, 13, 11, 11, 10, 10, 11, 11, 9, 13], none⟩,
    .forward ⟨[17, 7, 4, 4, 2, 2, 4, 4, 0, 8], none⟩,
    .forward ⟨[8, 15, 11, 8, 6, 4, 6, 8, 4, 8], some 16⟩,
    .forward ⟨[17, 11, 3, 17, 12, 8, 12, 16, 8, 17], some 12⟩,
    .forward ⟨[8, 10, 5, 11, 11, 11, 11, 10, 15, 16, 11], none⟩,
    .forward ⟨[17, 0, 12, 3, 4, 4, 4, 2, 12, 14, 4], none⟩,
    .forward ⟨[8, 8, 3, 6, 7, 8, 8, 6, 5, 8, 9], some 8⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7, 7, 7, 7, 7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[14, 14, 14, 14, 14, 14, 14, 14, 15], some 16⟩,
    .forward ⟨[5, 10, 10, 10, 10, 10, 10, 10, 11, 13], none⟩,
    .forward ⟨[11, 1, 2, 2, 2, 2, 2, 2, 4, 8], none⟩,
    .forward ⟨[2, 3, 3, 4, 4, 4, 4, 4, 6, 12], some 16⟩,
    .forward ⟨[4, 6, 6, 8, 8, 8, 8, 8, 13, 5], some 14⟩,
    .forward ⟨[8, 12, 12, 16, 16, 16, 16, 17, 6, 12], some 8⟩,
    .forward ⟨[17, 5, 6, 14, 14, 14, 14, 15, 14, 4], some 18⟩,
    .forward ⟨[8, 13, 11, 11, 10, 10, 10, 11, 11, 9, 13], none⟩,
    .forward ⟨[17, 7, 4, 4, 2, 2, 2, 4, 4, 0, 8], none⟩,
    .forward ⟨[8, 15, 11, 8, 6, 4, 4, 6, 8, 4, 8], some 16⟩,
    .forward ⟨[17, 11, 3, 17, 12, 8, 8, 12, 16, 8, 17], some 12⟩,
    .forward ⟨[8, 10, 5, 11, 11, 11, 16, 11, 10, 15, 16, 11], none⟩,
    .forward ⟨[17, 0, 12, 3, 4, 4, 14, 4, 2, 12, 14, 4], none⟩,
    .forward ⟨[8, 8, 3, 6, 7, 8, 9, 9, 6, 5, 8, 9], some 8⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7], ⟨[18, 7], some 0⟩, [
    .exchange [18] ⟨[], some 0⟩ false,
    .forward ⟨[9, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 7], none⟩,
    .forward ⟨[10, 6, 12, 10, 10, 10, 10, 10, 10, 10, 10, 12], some 14⟩,
    .forward ⟨[1, 7, 9, 4, 2, 2, 2, 2, 2, 2, 2, 4, 8], none⟩]⟩,
  ⟨[7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], ⟨[18, 7], some 0⟩, [
    .exchange [18] ⟨[], some 0⟩ false,
    .forward ⟨[9, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 7], none⟩,
    .forward ⟨[10, 6, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12], some 14⟩,
    .forward ⟨[1, 7, 9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8], none⟩]⟩]

theorem verifiedChunk07_0 : (tableChunk07_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
