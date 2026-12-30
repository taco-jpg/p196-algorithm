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

def witnesses14 : List Certificate := [
  ⟨[14], [14, 14], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16] ⟨[6, 1], none⟩ false,
    .forward ⟨[15, 13, 10, 9, 13, 2], none⟩,
    .forward ⟨[6, 10, 5, 1, 4, 6], some 4⟩,
    .forward ⟨[13, 0, 11, 2, 8, 12], some 8⟩,
    .forward ⟨[4, 4, 2, 4, 10, 11, 11], none⟩,
    .forward ⟨[8, 8, 4, 9, 1, 4, 4], none⟩]⟩,
  ⟨[14], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[5, 12], none⟩,
    .forward ⟨[11, 5], none⟩,
    .forward ⟨[2, 7], some 10⟩,
    .forward ⟨[4, 15], some 0⟩,
    .forward ⟨[9, 10], some 2⟩,
    .forward ⟨[10, 0, 3], none⟩,
    .forward ⟨[1, 1, 3], some 6⟩]⟩,
  ⟨[14], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true,
    .forward ⟨[10, 4, 12], some 14⟩,
    .forward ⟨[1, 5, 7, 8], none⟩]⟩,
  ⟨[14], [17], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16] ⟨[6, 1], none⟩ false,
    .forward ⟨[15, 13, 15, 13, 2], none⟩,
    .forward ⟨[6, 10, 10, 10, 6], some 4⟩,
    .forward ⟨[13, 1, 2, 1, 13], some 8⟩,
    .forward ⟨[4, 5, 3, 3, 5, 12], none⟩,
    .forward ⟨[8, 10, 6, 6, 11, 5], none⟩,
    .forward ⟨[17, 0, 13, 13, 2, 11], none⟩,
    .forward ⟨[8, 8, 4, 8, 6, 4], some 4⟩]⟩,
  ⟨[14], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true,
    .forward ⟨[5, 12, 7], none⟩,
    .forward ⟨[11, 4, 15], none⟩,
    .forward ⟨[2, 6, 10], some 12⟩,
    .forward ⟨[4, 13, 1], some 6⟩,
    .forward ⟨[9, 6, 3], some 12⟩,
    .forward ⟨[18, 12, 7], some 4⟩,
    .forward ⟨[9, 12, 10, 11], none⟩,
    .forward ⟨[10, 2, 4, 3], some 4⟩,
    .forward ⟨[1, 3, 6, 7, 7], none⟩]⟩]

theorem verified14 : witnesses14.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
