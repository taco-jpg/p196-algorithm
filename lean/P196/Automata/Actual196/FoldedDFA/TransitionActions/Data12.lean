import P196.Automata.Actual196.FoldedDFA.TransitionActions.Core

/-! Generated certificates for the stated transition-action inequalities. -/
namespace Fusion196.TransitionActions
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
open Fusion196.LocalCounts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def witnesses12 : List Certificate := [
  ⟨[12], [12, 12], ⟨[8, 10, 11, 1, 6, 5, 12, 12, 15, 12, 12, 2, 2, 15, 1, 8, 13, 9, 13], some 16⟩, [
    .exchange [8, 10, 11, 1, 6, 5] ⟨[12, 15, 12, 12, 2, 2, 15, 1, 8, 13, 9, 13], some 16⟩ false,
    .forward ⟨[17, 1, 3, 3, 12, 11, 5, 6, 6, 12, 6, 5, 5, 5, 10, 3, 17, 7, 0, 8], some 14⟩,
    .forward ⟨[8, 9, 4, 6, 6, 5, 7, 11, 12, 9, 9, 11, 10, 10, 6, 4, 11, 15, 7, 8, 13], none⟩,
    .forward ⟨[16, 18, 8, 12, 12, 10, 15, 3, 6, 0, 0, 4, 2, 1, 13, 9, 3, 11, 15, 17, 7], none⟩,
    .forward ⟨[7, 16, 17, 11, 6, 4, 7, 9, 9, 6, 0, 4, 6, 3, 5, 3, 13, 5, 8, 14, 15], some 14⟩,
    .forward ⟨[15, 13, 16, 3, 13, 8, 14, 18, 18, 12, 0, 8, 12, 6, 10, 7, 6, 11, 17, 9, 12], some 10⟩,
    .forward ⟨[6, 10, 11, 10, 7, 12, 13, 14, 18, 12, 3, 8, 11, 9, 7, 8, 13, 8, 10, 8, 3, 4], none⟩,
    .forward ⟨[13, 1, 4, 1, 16, 5, 8, 10, 18, 5, 7, 17, 2, 9, 15, 17, 6, 18, 0, 17, 6, 8], none⟩,
    .forward ⟨[4, 5, 5, 5, 8, 12, 13, 9, 10, 14, 12, 15, 10, 12, 5, 14, 14, 15, 9, 8, 14, 14], some 16⟩,
    .forward ⟨[8, 10, 10, 10, 17, 5, 8, 0, 2, 10, 6, 12, 2, 5, 12, 9, 10, 11, 9, 18, 9, 10], some 14⟩,
    .forward ⟨[17, 1, 2, 2, 15, 11, 16, 0, 5, 0, 14, 4, 5, 11, 5, 0, 2, 4, 0, 18, 0, 2], some 10⟩,
    .forward ⟨[8, 9, 3, 4, 8, 8, 9, 7, 5, 5, 5, 9, 9, 7, 7, 5, 2, 6, 4, 9, 9, 2, 3], none⟩]⟩,
  ⟨[12], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true,
    .forward ⟨[13, 5], none⟩,
    .forward ⟨[4, 9], some 10⟩,
    .forward ⟨[9, 9], some 0⟩]⟩,
  ⟨[12], [14], ⟨[10, 6, 14], some 14⟩, [
    .exchange [10, 6] ⟨[], some 14⟩ true,
    .forward ⟨[1, 7, 9, 8], none⟩]⟩,
  ⟨[12], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[3, 10], none⟩,
    .forward ⟨[7, 1], none⟩]⟩,
  ⟨[12], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true,
    .forward ⟨[10, 2, 10], some 14⟩,
    .forward ⟨[1, 3, 3, 6], none⟩]⟩,
  ⟨[12], [17], ⟨[13, 0, 9, 8, 12], some 8⟩, [
    .exchange [13, 0, 9, 8] ⟨[], some 8⟩ false,
    .forward ⟨[4, 4, 9, 17, 16, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 14, 14], none⟩,
    .forward ⟨[17, 9, 9, 11, 10, 10], none⟩,
    .forward ⟨[8, 8, 0, 2, 3, 2], some 2⟩]⟩,
  ⟨[12], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true,
    .forward ⟨[3, 10, 7], none⟩,
    .forward ⟨[7, 0, 15], none⟩,
    .forward ⟨[14, 1, 11], none⟩,
    .forward ⟨[5, 6, 3], some 4⟩]⟩]

theorem verified12 : witnesses12.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
