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

def witnesses15 : List Certificate := [
  ⟨[15], [15, 15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ false,
    .forward ⟨[6, 12, 13], none⟩,
    .forward ⟨[13, 5, 8], none⟩,
    .forward ⟨[4, 9, 13], some 16⟩,
    .forward ⟨[9, 9, 7], some 14⟩,
    .forward ⟨[18, 18, 15], some 8⟩,
    .forward ⟨[9, 18, 15, 14], none⟩,
    .forward ⟨[10, 8, 15, 11], some 10⟩,
    .forward ⟨[1, 9, 14, 8, 3], none⟩,
    .forward ⟨[3, 9, 8, 17, 6], none⟩,
    .forward ⟨[6, 18, 17, 14, 13], none⟩,
    .forward ⟨[13, 17, 16, 10, 8], none⟩,
    .forward ⟨[4, 12, 15, 8, 9], some 16⟩,
    .forward ⟨[9, 5, 11, 18, 9], some 12⟩,
    .forward ⟨[18, 11, 3, 18, 0], some 6⟩,
    .forward ⟨[9, 11, 5, 12, 9, 6], none⟩,
    .forward ⟨[10, 1, 7, 8, 2, 16], some 12⟩,
    .forward ⟨[1, 2, 8, 15, 10, 9, 10], none⟩,
    .forward ⟨[2, 4, 17, 11, 2, 0, 2], none⟩,
    .forward ⟨[4, 9, 15, 3, 5, 0, 4], none⟩,
    .forward ⟨[9, 9, 10, 7, 10, 0, 8], none⟩,
    .forward ⟨[10, 9, 0, 8, 8, 1, 8], some 16⟩,
    .forward ⟨[1, 0, 10, 8, 16, 9, 9, 15], none⟩,
    .forward ⟨[2, 1, 0, 18, 13, 0, 0, 12], none⟩,
    .forward ⟨[4, 2, 1, 17, 7, 1, 1, 5], none⟩,
    .forward ⟨[8, 4, 3, 14, 15, 2, 2, 10], none⟩,
    .forward ⟨[16, 8, 7, 9, 11, 5, 5, 1], none⟩,
    .forward ⟨[7, 15, 15, 17, 1, 7, 10, 6], some 2⟩,
    .forward ⟨[15, 11, 12, 15, 3, 15, 0, 13], some 4⟩,
    .forward ⟨[6, 8, 5, 9, 9, 9, 6, 4, 8], none⟩]⟩,
  ⟨[15], [16], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ false,
    .forward ⟨[7, 14], none⟩,
    .forward ⟨[15, 9], none⟩,
    .forward ⟨[6, 6], some 0⟩]⟩,
  ⟨[15], [17], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ false,
    .forward ⟨[8, 15], none⟩,
    .forward ⟨[17, 11], none⟩,
    .forward ⟨[8, 10], some 4⟩,
    .forward ⟨[17, 0], some 10⟩,
    .forward ⟨[8, 8, 1], none⟩]⟩,
  ⟨[15], [18], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ false,
    .forward ⟨[9, 16], none⟩,
    .forward ⟨[10, 6], some 14⟩,
    .forward ⟨[1, 7, 11], none⟩,
    .forward ⟨[2, 15, 3], none⟩,
    .forward ⟨[5, 10, 7], none⟩,
    .forward ⟨[11, 0, 15], none⟩,
    .forward ⟨[2, 2, 6], some 12⟩,
    .forward ⟨[4, 4, 13], some 4⟩,
    .forward ⟨[8, 9, 6], some 10⟩,
    .forward ⟨[16, 18, 13], some 0⟩,
    .forward ⟨[7, 16, 13, 4], none⟩,
    .forward ⟨[15, 13, 7, 9], none⟩,
    .forward ⟨[6, 10, 11, 16], some 18⟩,
    .forward ⟨[13, 1, 4, 14], some 18⟩,
    .forward ⟨[4, 5, 5, 9, 14], none⟩,
    .forward ⟨[8, 10, 11, 9, 9], none⟩,
    .forward ⟨[17, 1, 4, 0, 0], none⟩,
    .forward ⟨[8, 9, 5, 4, 0], some 0⟩]⟩]

theorem verified15 : witnesses15.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
