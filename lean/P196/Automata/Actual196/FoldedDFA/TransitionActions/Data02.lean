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

def witnesses2 : List Certificate := [
  ⟨[2], [2, 2], ⟨[2, 2, 6, 14], some 16⟩, [
    .exchange [] ⟨[2, 6, 14], some 16⟩ false,
    .forward ⟨[4, 4, 4, 13, 9], some 14⟩,
    .forward ⟨[8, 8, 9, 7, 0], some 10⟩,
    .forward ⟨[16, 16, 18, 14, 1], some 0⟩,
    .forward ⟨[7, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 5, 5, 4, 6], some 4⟩]⟩,
  ⟨[2], [3], ⟨[9, 3], some 10⟩, [
    .exchange [9] ⟨[], some 10⟩ true,
    .forward ⟨[18, 5], some 0⟩,
    .forward ⟨[9, 14, 5], none⟩,
    .forward ⟨[10, 4, 10], some 10⟩,
    .forward ⟨[1, 5, 5, 2], none⟩]⟩,
  ⟨[2], [4], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ true,
    .forward ⟨[5, 3], some 10⟩,
    .forward ⟨[10, 7], some 0⟩,
    .forward ⟨[1, 8, 7], none⟩]⟩,
  ⟨[2], [5], ⟨[2, 15, 3, 2], none⟩, [
    .exchange [2, 15, 3] ⟨[], none⟩ false,
    .forward ⟨[5, 10, 7, 10], none⟩,
    .forward ⟨[11, 0, 16, 1], none⟩,
    .forward ⟨[2, 2, 7, 8], some 2⟩]⟩,
  ⟨[2], [6], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ true,
    .forward ⟨[5, 7], none⟩]⟩,
  ⟨[2], [7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ true,
    .forward ⟨[5], some 16⟩,
    .forward ⟨[11], some 12⟩,
    .forward ⟨[2, 5], none⟩]⟩,
  ⟨[2], [8], ⟨[2, 15, 3, 2], none⟩, [
    .exchange [] ⟨[15, 3, 2], none⟩ false,
    .forward ⟨[17, 10, 7, 4], none⟩,
    .forward ⟨[8, 9, 8, 11], some 8⟩,
    .forward ⟨[16, 18, 17, 2], some 18⟩,
    .forward ⟨[7, 16, 17, 10, 11], none⟩,
    .forward ⟨[15, 13, 16, 2, 4], none⟩,
    .forward ⟨[6, 10, 11, 9, 6], some 8⟩,
    .forward ⟨[13, 1, 3, 9, 13], some 16⟩,
    .forward ⟨[4, 5, 4, 13, 3, 11], none⟩,
    .forward ⟨[8, 10, 9, 6, 8, 3], none⟩,
    .forward ⟨[17, 0, 9, 13, 16, 6], none⟩,
    .forward ⟨[8, 8, 10, 3, 11, 13], some 12⟩,
    .forward ⟨[16, 17, 0, 8, 3, 8], some 6⟩,
    .forward ⟨[7, 15, 8, 8, 11, 11, 14], none⟩,
    .forward ⟨[15, 10, 17, 17, 3, 4, 10], none⟩,
    .forward ⟨[6, 7, 9, 16, 11, 7, 5], some 2⟩,
    .forward ⟨[12, 15, 9, 13, 3, 15, 10], some 4⟩,
    .forward ⟨[3, 9, 6, 4, 7, 9, 7, 5], none⟩]⟩,
  ⟨[2], [9], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ true,
    .forward ⟨[4, 7], some 0⟩]⟩,
  ⟨[2], [10], ⟨[10, 6, 14], some 14⟩, [
    .exchange [] ⟨[6, 14], some 14⟩ true,
    .forward ⟨[4, 13, 9], some 10⟩,
    .forward ⟨[9, 7, 0], some 2⟩]⟩,
  ⟨[2], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[8, 5], some 8⟩]⟩,
  ⟨[2], [12], ⟨[2, 15, 3, 2], none⟩, [
    .exchange [] ⟨[15, 3, 2], none⟩ false,
    .forward ⟨[3, 9, 9, 5], some 4⟩]⟩,
  ⟨[2], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[2], [14], ⟨[10, 6, 14], some 14⟩, [
    .exchange [10, 6] ⟨[], some 14⟩ true,
    .forward ⟨[1, 7, 8, 7], none⟩]⟩,
  ⟨[2], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[5], some 12⟩,
    .forward ⟨[11], some 4⟩,
    .forward ⟨[2, 6], none⟩]⟩,
  ⟨[2], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true]⟩,
  ⟨[2], [17], ⟨[2, 2, 6, 14], some 16⟩, [
    .exchange [] ⟨[2, 6, 14], some 16⟩ false,
    .forward ⟨[8, 10, 8, 11, 12], none⟩,
    .forward ⟨[17, 0, 18, 3, 6], none⟩,
    .forward ⟨[8, 8, 9, 12, 9], some 12⟩,
    .forward ⟨[16, 17, 9, 5, 0], some 6⟩,
    .forward ⟨[7, 15, 7, 15, 5, 6], none⟩,
    .forward ⟨[15, 10, 16, 10, 11, 12], none⟩,
    .forward ⟨[6, 7, 8, 8, 3, 5], some 6⟩]⟩,
  ⟨[2], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true]⟩]

theorem verified2 : witnesses2.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
