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

def tableChunk09_0 : List Certificate := [
  ⟨[9], [9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 9, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 9, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 9, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 9, 9, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 9, 9, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 9, 9, 9, 9, 9, 6, 9, 4], none⟩]⟩,
  ⟨[9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 9, 4], none⟩]⟩]

theorem verifiedChunk09_0 : (tableChunk09_0.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
