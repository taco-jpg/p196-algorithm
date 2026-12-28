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

def witnesses3 : List Certificate := [
  ⟨[3], [3, 3], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[18, 6, 7], some 0⟩,
    .forward ⟨[9, 15, 13, 7], none⟩,
    .forward ⟨[10, 5, 10, 11], some 14⟩,
    .forward ⟨[1, 6, 6, 3, 7], none⟩]⟩,
  ⟨[3], [4], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ true,
    .forward ⟨[7, 3], some 10⟩,
    .forward ⟨[14, 7], some 0⟩,
    .forward ⟨[5, 12, 7], none⟩,
    .forward ⟨[11, 4, 15], none⟩,
    .forward ⟨[2, 6, 10], some 12⟩,
    .forward ⟨[4, 13, 1], some 6⟩,
    .forward ⟨[9, 6, 3], some 12⟩,
    .forward ⟨[18, 12, 7], some 4⟩,
    .forward ⟨[9, 12, 10, 11], none⟩,
    .forward ⟨[10, 2, 4, 3], some 4⟩,
    .forward ⟨[1, 3, 6, 7, 7], none⟩]⟩,
  ⟨[3], [5], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[18, 11], some 0⟩,
    .forward ⟨[9, 11, 2], none⟩,
    .forward ⟨[10, 1, 4], some 4⟩,
    .forward ⟨[1, 2, 5, 8], none⟩]⟩,
  ⟨[3], [6], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ true,
    .forward ⟨[7, 7], none⟩]⟩,
  ⟨[3], [7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ true,
    .forward ⟨[7], some 16⟩,
    .forward ⟨[15], some 12⟩,
    .forward ⟨[6, 9], none⟩]⟩,
  ⟨[3], [8], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[18, 17], some 0⟩,
    .forward ⟨[9, 17, 8], none⟩,
    .forward ⟨[10, 7, 16], some 16⟩,
    .forward ⟨[1, 8, 14, 14], none⟩,
    .forward ⟨[2, 17, 9, 10], none⟩,
    .forward ⟨[5, 15, 0, 2], none⟩,
    .forward ⟨[11, 10, 1, 4], none⟩,
    .forward ⟨[2, 3, 2, 5], some 8⟩]⟩,
  ⟨[3], [9], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ true,
    .forward ⟨[6, 7], some 0⟩]⟩,
  ⟨[3], [10], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[10, 0, 2], none⟩,
    .forward ⟨[1, 1, 2], some 4⟩]⟩,
  ⟨[3], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[8, 7], some 8⟩]⟩,
  ⟨[3], [12], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[10, 2, 4], none⟩,
    .forward ⟨[1, 3, 6], some 8⟩]⟩,
  ⟨[3], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[3], [14], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[10, 4, 6], none⟩,
    .forward ⟨[1, 5, 10], some 12⟩,
    .forward ⟨[2, 11, 1], some 6⟩,
    .forward ⟨[5, 2, 3], some 12⟩,
    .forward ⟨[10, 4, 7], some 4⟩,
    .forward ⟨[1, 5, 11, 11], none⟩,
    .forward ⟨[2, 11, 3, 4], none⟩,
    .forward ⟨[5, 2, 7, 8], none⟩]⟩,
  ⟨[3], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[7], some 12⟩,
    .forward ⟨[15], some 4⟩,
    .forward ⟨[6, 10], none⟩,
    .forward ⟨[13, 1], none⟩,
    .forward ⟨[4, 5], some 2⟩]⟩,
  ⟨[3], [16], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[10, 6, 8], none⟩,
    .forward ⟨[1, 7, 14], some 16⟩,
    .forward ⟨[2, 15, 9], some 14⟩,
    .forward ⟨[5, 11, 0], some 10⟩,
    .forward ⟨[11, 2, 2], some 0⟩,
    .forward ⟨[2, 4, 4, 2], none⟩]⟩,
  ⟨[3], [17], ⟨[2, 15, 3, 2], none⟩, [
    .exchange [2, 15] ⟨[2], none⟩ false,
    .forward ⟨[5, 11, 15, 5], none⟩,
    .forward ⟨[11, 3, 11, 11], none⟩,
    .forward ⟨[2, 5, 5, 4], some 4⟩]⟩,
  ⟨[3], [18], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ false,
    .forward ⟨[10, 8, 10], none⟩,
    .forward ⟨[1, 9, 9], some 2⟩]⟩]

theorem verified3 : witnesses3.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
