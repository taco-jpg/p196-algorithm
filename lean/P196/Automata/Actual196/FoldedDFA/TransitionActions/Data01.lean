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

def witnesses1 : List Certificate := [
  ⟨[1], [1, 1], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 13, 2, 2], none⟩,
    .forward ⟨[6, 10, 4, 4, 6, 4], some 4⟩,
    .forward ⟨[13, 0, 9, 8, 12, 8], some 8⟩,
    .forward ⟨[4, 4, 9, 17, 11, 11, 16], none⟩,
    .forward ⟨[8, 9, 9, 15, 4, 4, 14], none⟩,
    .forward ⟨[17, 9, 9, 10, 9, 9, 9], none⟩,
    .forward ⟨[8, 8, 0, 1, 1, 0, 0], some 0⟩]⟩,
  ⟨[1], [2], ⟨[2, 2, 6, 14], some 16⟩, [
    .exchange [2] ⟨[6, 14], some 16⟩ true,
    .forward ⟨[4, 2, 13, 9], some 14⟩,
    .forward ⟨[8, 5, 7, 0], some 10⟩,
    .forward ⟨[16, 10, 14, 1], some 0⟩,
    .forward ⟨[7, 8, 6, 6, 1], none⟩]⟩,
  ⟨[1], [3], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ true,
    .forward ⟨[18, 3], some 0⟩,
    .forward ⟨[9, 12, 3], none⟩,
    .forward ⟨[10, 2, 6], some 6⟩,
    .forward ⟨[1, 3, 8, 12], none⟩,
    .forward ⟨[2, 6, 17, 5], none⟩,
    .forward ⟨[4, 13, 14, 11], none⟩,
    .forward ⟨[9, 7, 10, 4], none⟩,
    .forward ⟨[18, 15, 0, 9], none⟩,
    .forward ⟨[9, 15, 6, 9], some 18⟩,
    .forward ⟨[10, 5, 12, 16, 8], none⟩,
    .forward ⟨[1, 6, 8, 10, 15], some 16⟩,
    .forward ⟨[2, 12, 17, 1, 12], some 14⟩,
    .forward ⟨[5, 5, 15, 4, 5], some 10⟩,
    .forward ⟨[10, 11, 10, 9, 11], some 0⟩,
    .forward ⟨[1, 3, 3, 1, 2, 2], none⟩]⟩,
  ⟨[1], [4], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ true,
    .forward ⟨[3, 3], some 10⟩,
    .forward ⟨[6, 7], some 0⟩]⟩,
  ⟨[1], [5], ⟨[1, 7, 11, 10], none⟩, [
    .exchange [] ⟨[7, 11, 10], none⟩ false,
    .forward ⟨[10, 15, 3, 2], none⟩,
    .forward ⟨[1, 7, 9, 5], some 4⟩]⟩,
  ⟨[1], [6], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ true,
    .forward ⟨[3, 7], none⟩]⟩,
  ⟨[1], [7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ true,
    .forward ⟨[3], some 16⟩,
    .forward ⟨[7], some 12⟩,
    .forward ⟨[15], some 4⟩,
    .forward ⟨[6, 10], none⟩,
    .forward ⟨[13, 1], none⟩,
    .forward ⟨[4, 5], some 2⟩]⟩,
  ⟨[1], [8], ⟨[1, 7, 11, 10], none⟩, [
    .exchange [] ⟨[7, 11, 10], none⟩ false,
    .forward ⟨[16, 15, 3, 2], none⟩,
    .forward ⟨[7, 13, 9, 5], some 4⟩,
    .forward ⟨[15, 6, 9, 11], some 8⟩,
    .forward ⟨[6, 12, 16, 1, 10], none⟩,
    .forward ⟨[13, 5, 13, 4, 1], none⟩,
    .forward ⟨[4, 9, 9, 8, 5], some 2⟩]⟩,
  ⟨[1], [9], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ true,
    .forward ⟨[2, 7], some 0⟩]⟩,
  ⟨[1], [10], ⟨[10, 6, 14], some 14⟩, [
    .exchange [] ⟨[6, 14], some 14⟩ true,
    .forward ⟨[2, 13, 9], some 10⟩,
    .forward ⟨[5, 7, 0], some 2⟩]⟩,
  ⟨[1], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[8, 3], some 8⟩]⟩,
  ⟨[1], [12], ⟨[1, 7, 11, 10], none⟩, [
    .exchange [] ⟨[7, 11, 10], none⟩ false,
    .forward ⟨[3, 10, 9, 3], some 2⟩,
    .forward ⟨[7, 0, 9, 7], some 4⟩]⟩,
  ⟨[1], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[1], [14], ⟨[10, 6, 14], some 14⟩, [
    .exchange [10, 6] ⟨[], some 14⟩ true,
    .forward ⟨[1, 7, 7, 6], none⟩]⟩,
  ⟨[1], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[3], some 12⟩,
    .forward ⟨[7], some 4⟩]⟩,
  ⟨[1], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true]⟩,
  ⟨[1], [17], ⟨[7, 16, 14, 6, 1], none⟩, [
    .exchange [7, 16, 14, 6] ⟨[], none⟩ false,
    .forward ⟨[15, 13, 9, 14, 15], none⟩,
    .forward ⟨[6, 10, 4, 5, 11], some 12⟩,
    .forward ⟨[13, 0, 9, 11, 3], some 6⟩,
    .forward ⟨[4, 4, 10, 1, 5, 9], none⟩,
    .forward ⟨[8, 9, 0, 3, 10, 18], none⟩,
    .forward ⟨[16, 18, 0, 7, 1, 18], none⟩,
    .forward ⟨[7, 16, 9, 7, 8, 10], some 18⟩,
    .forward ⟨[15, 12, 9, 15, 17, 1], some 18⟩,
    .forward ⟨[6, 9, 3, 6, 14, 9, 10], none⟩,
    .forward ⟨[12, 18, 6, 13, 9, 0, 2], none⟩,
    .forward ⟨[3, 12, 15, 10, 3, 10, 2], some 4⟩,
    .forward ⟨[7, 5, 12, 1, 8, 0, 5], some 8⟩,
    .forward ⟨[14, 11, 4, 3, 16, 0, 10], some 16⟩,
    .forward ⟨[5, 7, 6, 7, 10, 7, 1, 8], none⟩,
    .forward ⟨[10, 14, 12, 15, 0, 15, 2, 16], none⟩,
    .forward ⟨[1, 6, 8, 9, 6, 6, 8, 9], some 14⟩,
    .forward ⟨[2, 12, 16, 18, 12, 12, 17, 9], some 8⟩,
    .forward ⟨[5, 5, 14, 18, 6, 6, 15, 9], some 18⟩,
    .forward ⟨[10, 11, 9, 17, 13, 13, 11, 0], some 18⟩,
    .forward ⟨[1, 3, 2, 8, 12, 8, 6, 2, 9], none⟩,
    .forward ⟨[2, 6, 4, 17, 4, 17, 12, 4, 18], none⟩,
    .forward ⟨[4, 12, 9, 14, 10, 15, 5, 10, 17], none⟩,
    .forward ⟨[9, 5, 0, 10, 2, 11, 12, 1, 16], none⟩,
    .forward ⟨[18, 10, 1, 0, 6, 3, 5, 4, 13], none⟩,
    .forward ⟨[9, 10, 2, 1, 6, 9, 8, 9, 8], some 8⟩,
    .forward ⟨[10, 0, 3, 3, 7, 15, 17, 17, 17, 16], none⟩,
    .forward ⟨[1, 1, 3, 6, 10, 13, 14, 16, 16, 15], some 14⟩,
    .forward ⟨[2, 2, 6, 13, 1, 8, 10, 14, 14, 12], some 10⟩,
    .forward ⟨[4, 4, 13, 6, 3, 17, 1, 10, 10, 6], some 2⟩,
    .forward ⟨[8, 9, 6, 13, 7, 14, 4, 1, 1, 13], some 4⟩,
    .forward ⟨[16, 18, 13, 6, 16, 8, 9, 2, 3, 6], some 10⟩,
    .forward ⟨[7, 16, 13, 10, 13, 15, 17, 11, 5, 9, 7], none⟩,
    .forward ⟨[15, 13, 8, 2, 8, 12, 16, 3, 11, 18, 14], none⟩,
    .forward ⟨[6, 10, 12, 10, 10, 11, 10, 10, 5, 11, 14], some 10⟩,
    .forward ⟨[13, 1, 6, 2, 2, 4, 2, 1, 12, 3, 10], some 2⟩,
    .forward ⟨[4, 5, 7, 8, 4, 6, 6, 3, 4, 6, 4, 3], none⟩]⟩,
  ⟨[1], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true]⟩]

theorem verified1 : witnesses1.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
