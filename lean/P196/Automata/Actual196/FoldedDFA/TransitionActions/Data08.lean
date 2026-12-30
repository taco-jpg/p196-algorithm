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

def witnesses8 : List Certificate := [
  ⟨[8], [8, 8], ⟨[8, 9, 7, 0], some 10⟩, [
    .exchange [] ⟨[9, 7, 0], some 10⟩ false,
    .forward ⟨[16, 16, 18, 14, 1], some 0⟩,
    .forward ⟨[7, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 5, 5, 4, 6], some 4⟩]⟩,
  ⟨[8], [9], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ true,
    .forward ⟨[16, 7], some 0⟩,
    .forward ⟨[7, 14, 7], none⟩,
    .forward ⟨[15, 8, 15], none⟩,
    .forward ⟨[6, 14, 14], some 12⟩,
    .forward ⟨[13, 9, 10], some 6⟩,
    .forward ⟨[4, 4, 1, 7], none⟩]⟩,
  ⟨[8], [10], ⟨[10, 6, 14], some 14⟩, [
    .exchange [] ⟨[6, 14], some 14⟩ true,
    .forward ⟨[16, 13, 9], some 10⟩,
    .forward ⟨[7, 11, 4, 1], none⟩,
    .forward ⟨[15, 2, 9, 2], none⟩,
    .forward ⟨[6, 8, 11, 11], some 4⟩,
    .forward ⟨[12, 17, 3, 3], some 10⟩,
    .forward ⟨[3, 11, 11, 6, 4], none⟩,
    .forward ⟨[7, 3, 3, 13, 8], none⟩,
    .forward ⟨[14, 6, 7, 6, 17], none⟩,
    .forward ⟨[5, 11, 13, 13, 14], some 16⟩,
    .forward ⟨[11, 3, 8, 8, 10], some 14⟩,
    .forward ⟨[2, 5, 11, 16, 9, 6], none⟩,
    .forward ⟨[4, 11, 3, 13, 9, 13], none⟩,
    .forward ⟨[9, 2, 8, 7, 0, 8], none⟩]⟩,
  ⟨[8], [11], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11, 0, 15] ⟨[], none⟩ false,
    .forward ⟨[2, 2, 6, 8], some 4⟩]⟩,
  ⟨[8], [12], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11, 0, 15] ⟨[], none⟩ false,
    .forward ⟨[2, 2, 6, 9], some 6⟩]⟩,
  ⟨[8], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[8], [14], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11, 0, 15] ⟨[], none⟩ false,
    .forward ⟨[2, 2, 6, 11], some 10⟩,
    .forward ⟨[4, 4, 13, 3], some 2⟩,
    .forward ⟨[8, 9, 6, 7], some 4⟩]⟩,
  ⟨[8], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[17], some 12⟩,
    .forward ⟨[8, 11], none⟩,
    .forward ⟨[17, 3], none⟩,
    .forward ⟨[8, 11], some 6⟩,
    .forward ⟨[17, 2], some 14⟩,
    .forward ⟨[8, 10, 7], none⟩,
    .forward ⟨[17, 0, 15], none⟩,
    .forward ⟨[8, 8, 6], some 12⟩,
    .forward ⟨[16, 16, 13], some 4⟩,
    .forward ⟨[7, 14, 11, 8], none⟩,
    .forward ⟨[15, 9, 3, 17], none⟩,
    .forward ⟨[6, 5, 13, 11], some 16⟩,
    .forward ⟨[12, 11, 7, 4], some 14⟩,
    .forward ⟨[3, 5, 9, 11, 9], none⟩,
    .forward ⟨[6, 11, 9, 3, 0], none⟩,
    .forward ⟨[13, 2, 9, 7, 0], none⟩,
    .forward ⟨[4, 6, 11, 16, 7], some 0⟩,
    .forward ⟨[8, 13, 3, 13, 15], some 0⟩,
    .forward ⟨[17, 6, 8, 7, 11], some 2⟩,
    .forward ⟨[8, 14, 14, 15, 9, 4], none⟩,
    .forward ⟨[17, 9, 10, 11, 9, 9], none⟩,
    .forward ⟨[8, 8, 1, 3, 2, 0], some 0⟩]⟩,
  ⟨[8], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true]⟩,
  ⟨[8], [17], ⟨[8, 8, 0, 1, 0, 18], some 16⟩, [
    .exchange [] ⟨[8, 0, 1, 0, 18], some 16⟩ false,
    .forward ⟨[8, 16, 8, 1, 1, 9, 16], none⟩,
    .forward ⟨[17, 12, 17, 2, 3, 9, 13], none⟩,
    .forward ⟨[8, 11, 11, 10, 5, 13, 3], some 8⟩,
    .forward ⟨[17, 3, 4, 1, 12, 6, 7], some 16⟩,
    .forward ⟨[8, 11, 7, 5, 4, 9, 13, 14], none⟩,
    .forward ⟨[17, 2, 15, 10, 9, 9, 7, 10], none⟩,
    .forward ⟨[8, 10, 8, 7, 0, 9, 17, 8], some 2⟩,
    .forward ⟨[17, 0, 17, 14, 1, 9, 14, 17], some 4⟩,
    .forward ⟨[8, 8, 8, 13, 6, 11, 4, 13, 12], none⟩,
    .forward ⟨[16, 16, 17, 6, 14, 2, 10, 7, 6], none⟩,
    .forward ⟨[7, 14, 15, 14, 11, 7, 3, 8, 13], some 12⟩,
    .forward ⟨[15, 9, 12, 10, 3, 15, 6, 17, 7], some 6⟩,
    .forward ⟨[6, 6, 3, 4, 4, 9, 12, 14, 15, 13], none⟩,
    .forward ⟨[12, 12, 6, 8, 9, 9, 5, 10, 12, 8], none⟩,
    .forward ⟨[3, 6, 9, 14, 17, 18, 14, 6, 4, 11], some 16⟩,
    .forward ⟨[6, 13, 9, 9, 16, 18, 9, 13, 9, 3], some 14⟩,
    .forward ⟨[13, 7, 0, 0, 14, 18, 0, 7, 9, 8], some 8⟩,
    .forward ⟨[4, 11, 7, 0, 5, 14, 9, 7, 16, 17, 16], none⟩,
    .forward ⟨[9, 2, 15, 0, 11, 8, 9, 16, 13, 16, 14], none⟩,
    .forward ⟨[18, 5, 10, 2, 2, 18, 9, 13, 8, 14, 10], none⟩,
    .forward ⟨[9, 14, 6, 3, 4, 11, 9, 4, 12, 13, 6], some 2⟩,
    .forward ⟨[10, 4, 11, 9, 7, 6, 1, 14, 7, 7, 10, 8], none⟩,
    .forward ⟨[1, 5, 6, 1, 17, 13, 7, 6, 12, 14, 8, 9], some 16⟩,
    .forward ⟨[2, 10, 12, 3, 15, 7, 15, 13, 5, 9, 18, 9], some 12⟩,
    .forward ⟨[5, 1, 5, 8, 10, 16, 11, 7, 12, 9, 17, 0], some 6⟩,
    .forward ⟨[10, 2, 10, 17, 1, 14, 3, 16, 5, 0, 15, 1], some 12⟩,
    .forward ⟨[1, 3, 3, 9, 9, 6, 8, 10, 12, 5, 6, 7, 4], none⟩,
    .forward ⟨[2, 6, 6, 18, 18, 12, 17, 1, 5, 11, 12, 14, 8], none⟩,
    .forward ⟨[4, 12, 13, 17, 18, 6, 15, 3, 11, 3, 6, 9, 17], none⟩,
    .forward ⟨[9, 5, 8, 16, 17, 14, 10, 8, 2, 7, 13, 9, 15], none⟩,
    .forward ⟨[18, 10, 17, 13, 16, 10, 1, 17, 4, 15, 7, 0, 12], none⟩,
    .forward ⟨[9, 10, 9, 12, 11, 8, 2, 9, 12, 10, 13, 7, 3], some 6⟩,
    .forward ⟨[10, 0, 1, 3, 5, 10, 10, 12, 2, 4, 5, 11, 10, 9], none⟩,
    .forward ⟨[1, 1, 1, 4, 8, 6, 2, 4, 5, 6, 9, 7, 3, 1], some 0⟩]⟩,
  ⟨[8], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true]⟩]

theorem verified8 : witnesses8.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
