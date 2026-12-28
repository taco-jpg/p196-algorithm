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

def tableChunk16_0 : List Certificate := [
  ⟨[16], [16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 2, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 2, 2, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 10, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 2, 2, 2, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 10, 10, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 2, 2, 2, 2, 2, 6, 5, 4, 6], some 4⟩]⟩,
  ⟨[16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ false,
    .forward ⟨[7, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 1, 2, 2, 2, 2, 2, 2, 2, 2, 6, 5, 4, 6], some 4⟩]⟩]

theorem verifiedChunk16_0 : (tableChunk16_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
