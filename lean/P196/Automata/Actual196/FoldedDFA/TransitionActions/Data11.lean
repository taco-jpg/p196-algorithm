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

def witnesses11 : List Certificate := [
  ⟨[11], [11, 11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ false,
    .forward ⟨[9, 3, 4], some 10⟩,
    .forward ⟨[18, 6, 9], some 0⟩,
    .forward ⟨[9, 15, 15, 9], none⟩,
    .forward ⟨[10, 5, 12, 6], some 0⟩,
    .forward ⟨[1, 6, 8, 9, 6], none⟩]⟩,
  ⟨[11], [12], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ false,
    .forward ⟨[9, 5], some 10⟩,
    .forward ⟨[18, 11], some 0⟩,
    .forward ⟨[9, 11, 2], none⟩,
    .forward ⟨[10, 1, 4], some 4⟩,
    .forward ⟨[1, 2, 5, 8], none⟩]⟩,
  ⟨[11], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true,
    .forward ⟨[13, 3], none⟩,
    .forward ⟨[4, 7], some 6⟩]⟩,
  ⟨[11], [14], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ false,
    .forward ⟨[9, 9], some 10⟩,
    .forward ⟨[10, 9, 0], none⟩,
    .forward ⟨[1, 0, 10], some 0⟩,
    .forward ⟨[2, 1, 0], some 2⟩]⟩,
  ⟨[11], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[2, 9], none⟩]⟩,
  ⟨[11], [16], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ false,
    .forward ⟨[9, 13], some 10⟩,
    .forward ⟨[10, 3, 5], none⟩,
    .forward ⟨[1, 4, 8], some 10⟩,
    .forward ⟨[2, 8, 17], some 0⟩,
    .forward ⟨[4, 17, 14], some 2⟩,
    .forward ⟨[9, 15, 9], some 6⟩,
    .forward ⟨[10, 5, 5, 16], none⟩,
    .forward ⟨[1, 6, 10, 12], some 14⟩,
    .forward ⟨[2, 13, 1, 6], some 10⟩,
    .forward ⟨[5, 6, 3, 13], some 0⟩,
    .forward ⟨[10, 12, 7, 6], some 2⟩,
    .forward ⟨[1, 4, 10, 13, 8], none⟩,
    .forward ⟨[2, 9, 1, 7, 17], none⟩,
    .forward ⟨[4, 18, 2, 15, 15], none⟩,
    .forward ⟨[9, 16, 6, 11, 12], none⟩,
    .forward ⟨[10, 6, 13, 8, 5], some 6⟩,
    .forward ⟨[1, 7, 10, 12, 13, 11], none⟩,
    .forward ⟨[2, 15, 1, 6, 8, 4], none⟩,
    .forward ⟨[5, 10, 3, 12, 16, 8], none⟩,
    .forward ⟨[11, 0, 8, 5, 13, 17], none⟩,
    .forward ⟨[2, 2, 8, 13, 9, 12], some 16⟩,
    .forward ⟨[4, 4, 17, 7, 0, 6], some 14⟩,
    .forward ⟨[8, 9, 14, 15, 0, 13], some 8⟩,
    .forward ⟨[17, 9, 9, 11, 2, 6], some 18⟩,
    .forward ⟨[8, 8, 0, 2, 4, 8, 15], none⟩,
    .forward ⟨[16, 16, 0, 4, 8, 17, 11], none⟩,
    .forward ⟨[7, 14, 7, 4, 12, 16, 10], some 4⟩,
    .forward ⟨[15, 8, 15, 9, 5, 14, 1], some 10⟩,
    .forward ⟨[6, 14, 14, 5, 15, 10, 6, 2], none⟩,
    .forward ⟨[13, 9, 9, 12, 11, 1, 13, 4], none⟩,
    .forward ⟨[4, 4, 0, 3, 5, 3, 5, 8], some 8⟩]⟩,
  ⟨[11], [17], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ false,
    .forward ⟨[9, 15], some 10⟩,
    .forward ⟨[10, 5, 7], none⟩,
    .forward ⟨[1, 6, 12], some 14⟩,
    .forward ⟨[2, 13, 5], some 10⟩,
    .forward ⟨[5, 6, 12], some 0⟩,
    .forward ⟨[10, 13, 4], some 2⟩,
    .forward ⟨[1, 5, 8, 6], none⟩]⟩,
  ⟨[11], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true,
    .forward ⟨[2, 9, 7], none⟩]⟩]

theorem verified11 : witnesses11.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
