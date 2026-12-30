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

def witnesses0 : List Certificate := [
  ⟨[0], [0, 0], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11] ⟨[15, 8], none⟩ false,
    .forward ⟨[2, 2, 0, 6, 14], some 16⟩,
    .forward ⟨[4, 4, 0, 13, 9], some 14⟩,
    .forward ⟨[8, 8, 1, 7, 0], some 10⟩,
    .forward ⟨[16, 16, 2, 14, 1], some 0⟩,
    .forward ⟨[7, 14, 9, 7, 6, 1], none⟩,
    .forward ⟨[15, 8, 9, 15, 12, 2], none⟩,
    .forward ⟨[6, 14, 18, 5, 9, 5], some 4⟩,
    .forward ⟨[13, 9, 17, 11, 18, 10], some 8⟩,
    .forward ⟨[4, 4, 8, 10, 11, 10, 9], none⟩,
    .forward ⟨[8, 8, 17, 1, 4, 2, 0], none⟩,
    .forward ⟨[16, 17, 14, 3, 8, 4, 0], none⟩,
    .forward ⟨[7, 15, 13, 8, 11, 12, 4], some 0⟩,
    .forward ⟨[15, 11, 7, 18, 3, 5, 9], some 0⟩,
    .forward ⟨[6, 8, 9, 16, 12, 8, 14, 9], none⟩,
    .forward ⟨[12, 17, 9, 13, 5, 18, 9, 0], none⟩,
    .forward ⟨[3, 11, 8, 4, 9, 14, 8, 10], some 0⟩,
    .forward ⟨[7, 2, 17, 9, 9, 8, 18, 0], some 2⟩,
    .forward ⟨[14, 5, 14, 9, 9, 18, 16, 1], some 4⟩,
    .forward ⟨[5, 10, 10, 5, 0, 9, 16, 8, 5], none⟩,
    .forward ⟨[11, 1, 1, 11, 1, 9, 12, 17, 10], none⟩,
    .forward ⟨[2, 3, 2, 3, 3, 11, 2, 11, 9], some 2⟩,
    .forward ⟨[4, 6, 4, 6, 7, 2, 6, 2, 9], some 6⟩]⟩,
  ⟨[0], [1], ⟨[8, 8, 0, 1, 0, 18], some 16⟩, [
    .exchange [8, 8, 0] ⟨[0, 18], some 16⟩ true,
    .forward ⟨[16, 16, 0, 0, 1, 17], some 14⟩,
    .forward ⟨[7, 14, 7, 0, 1, 9, 13], none⟩,
    .forward ⟨[15, 8, 15, 0, 3, 9, 7], none⟩,
    .forward ⟨[6, 14, 14, 6, 3, 12, 16], some 14⟩,
    .forward ⟨[13, 9, 9, 13, 7, 5, 14], some 10⟩,
    .forward ⟨[4, 4, 0, 4, 11, 12, 10, 6], none⟩,
    .forward ⟨[8, 8, 0, 9, 3, 6, 1, 13], none⟩,
    .forward ⟨[16, 16, 0, 18, 6, 12, 3, 7], none⟩,
    .forward ⟨[7, 14, 7, 9, 15, 9, 6, 10], some 14⟩,
    .forward ⟨[15, 8, 16, 9, 10, 9, 14, 1], some 10⟩,
    .forward ⟨[6, 14, 15, 7, 1, 1, 5, 6, 2], none⟩,
    .forward ⟨[13, 9, 11, 15, 2, 2, 10, 12, 4], none⟩,
    .forward ⟨[4, 4, 2, 8, 8, 4, 3, 4, 7], some 8⟩]⟩,
  ⟨[0], [2], ⟨[2, 15, 3, 2], none⟩, [
    .exchange [2, 15, 3] ⟨[], none⟩ true,
    .forward ⟨[5, 10, 7, 0], none⟩,
    .forward ⟨[11, 0, 15, 0], none⟩,
    .forward ⟨[2, 2, 6, 6], some 0⟩]⟩,
  ⟨[0], [3], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ true,
    .forward ⟨[18, 1], some 0⟩,
    .forward ⟨[9, 10, 1], none⟩,
    .forward ⟨[10, 0, 2], some 2⟩,
    .forward ⟨[1, 1, 2, 4], none⟩]⟩,
  ⟨[0], [4], ⟨[5, 10, 7, 4], none⟩, [
    .exchange [5, 10, 7] ⟨[], none⟩ true,
    .forward ⟨[11, 0, 15, 0], none⟩,
    .forward ⟨[2, 2, 6, 6], some 0⟩]⟩,
  ⟨[0], [5], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11] ⟨[15, 8], none⟩ false,
    .forward ⟨[2, 7, 11, 14], some 16⟩,
    .forward ⟨[4, 15, 3, 10], some 14⟩,
    .forward ⟨[9, 10, 8, 1], some 10⟩,
    .forward ⟨[10, 0, 9, 9, 2], none⟩,
    .exchange [10] ⟨[9, 9, 2], none⟩ false,
    .forward ⟨[1, 6, 14, 18, 11], some 4⟩,
    .forward ⟨[2, 13, 9, 18, 3], some 10⟩,
    .forward ⟨[5, 7, 0, 17, 8], some 0⟩,
    .forward ⟨[10, 14, 1, 14, 17], some 0⟩,
    .forward ⟨[1, 6, 6, 6, 13, 8], none⟩,
    .forward ⟨[2, 12, 12, 13, 6, 17], none⟩,
    .forward ⟨[5, 5, 6, 7, 14, 15], none⟩,
    .forward ⟨[10, 10, 12, 15, 9, 12], none⟩,
    .forward ⟨[1, 2, 4, 9, 6, 3], some 6⟩]⟩,
  ⟨[0], [6], ⟨[10, 6, 14], some 14⟩, [
    .exchange [10] ⟨[14], some 14⟩ true,
    .forward ⟨[1, 1, 5, 10], none⟩,
    .forward ⟨[2, 2, 11, 1], none⟩,
    .forward ⟨[4, 5, 2, 3], none⟩]⟩,
  ⟨[0], [7], ⟨[13, 7], none⟩, [
    .exchange [13] ⟨[], none⟩ true,
    .forward ⟨[4, 4], some 0⟩]⟩,
  ⟨[0], [8], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11] ⟨[15, 8], none⟩ false,
    .forward ⟨[2, 10, 14, 14], some 16⟩,
    .forward ⟨[5, 1, 10, 10], some 14⟩,
    .forward ⟨[10, 3, 1, 2], some 10⟩,
    .forward ⟨[1, 4, 4, 3, 3], none⟩]⟩,
  ⟨[0], [9], ⟨[4, 4, 13, 9], some 14⟩, [
    .exchange [4, 4, 13] ⟨[], some 14⟩ true,
    .forward ⟨[8, 9, 6, 2], some 8⟩]⟩,
  ⟨[0], [10], ⟨[1, 7, 11, 10], none⟩, [
    .exchange [1, 7, 11] ⟨[], none⟩ true,
    .forward ⟨[2, 15, 2, 1], none⟩,
    .forward ⟨[5, 10, 5, 2], none⟩,
    .forward ⟨[11, 0, 11, 4], none⟩,
    .forward ⟨[2, 2, 2, 6], some 8⟩]⟩,
  ⟨[0], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[8, 1], some 8⟩]⟩,
  ⟨[0], [12], ⟨[13, 0, 9, 8, 12], some 8⟩, [
    .exchange [13] ⟨[9, 8, 12], some 8⟩ false,
    .forward ⟨[4, 7, 2, 18, 11, 11], none⟩,
    .forward ⟨[8, 14, 5, 17, 4, 4], none⟩,
    .forward ⟨[17, 8, 12, 14, 9, 8], none⟩,
    .forward ⟨[8, 16, 11, 8, 4, 18], some 16⟩,
    .forward ⟨[17, 13, 3, 17, 9, 17], some 14⟩,
    .forward ⟨[8, 12, 7, 11, 8, 8, 13], none⟩,
    .forward ⟨[17, 4, 16, 2, 17, 17, 7], none⟩,
    .forward ⟨[8, 12, 11, 9, 10, 16, 15], some 14⟩,
    .forward ⟨[17, 5, 4, 0, 2, 14, 12], some 10⟩,
    .forward ⟨[8, 13, 9, 4, 2, 7, 8, 4], none⟩,
    .forward ⟨[17, 6, 9, 9, 4, 14, 16, 8], none⟩,
    .forward ⟨[8, 14, 15, 18, 13, 9, 12, 15], some 16⟩,
    .forward ⟨[17, 9, 12, 18, 8, 0, 6, 12], some 14⟩,
    .forward ⟨[8, 8, 3, 12, 17, 8, 6, 9, 8], none⟩,
    .forward ⟨[16, 16, 7, 5, 15, 17, 12, 18, 16], none⟩,
    .forward ⟨[7, 14, 14, 12, 11, 14, 11, 12, 16], some 14⟩,
    .forward ⟨[15, 9, 10, 6, 4, 10, 4, 6, 14], some 10⟩,
    .forward ⟨[6, 6, 1, 7, 10, 5, 5, 10, 11, 6], none⟩,
    .forward ⟨[12, 12, 2, 15, 0, 11, 11, 1, 3, 13], none⟩,
    .forward ⟨[3, 6, 5, 8, 6, 2, 4, 3, 4, 7], some 8⟩]⟩,
  ⟨[0], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[0], [14], ⟨[10, 6, 14], some 14⟩, [
    .exchange [10, 6] ⟨[], some 14⟩ true,
    .forward ⟨[1, 7, 6, 5], none⟩]⟩,
  ⟨[0], [15], ⟨[2, 15, 3, 2], none⟩, [
    .exchange [2] ⟨[3, 2], none⟩ true]⟩,
  ⟨[0], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true]⟩,
  ⟨[0], [17], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11] ⟨[15, 8], none⟩ false,
    .forward ⟨[2, 10, 14, 14], some 16⟩,
    .forward ⟨[5, 1, 10, 10], some 14⟩,
    .forward ⟨[10, 3, 1, 2], some 10⟩,
    .forward ⟨[1, 4, 4, 3, 3], none⟩]⟩,
  ⟨[0], [18], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11] ⟨[15, 8], none⟩ false,
    .forward ⟨[2, 11, 15, 14], some 16⟩,
    .forward ⟨[5, 3, 12, 10], some 14⟩,
    .forward ⟨[10, 7, 5, 2], some 10⟩,
    .forward ⟨[1, 8, 12, 7, 3], none⟩,
    .forward ⟨[2, 17, 4, 15, 6], none⟩,
    .forward ⟨[5, 14, 10, 10, 13], none⟩,
    .forward ⟨[11, 9, 2, 2, 8], none⟩,
    .forward ⟨[2, 1, 12, 4, 10], some 16⟩,
    .forward ⟨[4, 3, 4, 10, 1], some 14⟩,
    .forward ⟨[8, 6, 9, 0, 4], some 8⟩]⟩]

theorem verified0 : witnesses0.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
