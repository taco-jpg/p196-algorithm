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

def witnesses5 : List Certificate := [
  ⟨[5], [5, 5], ⟨[5, 10, 7, 4], none⟩, [
    .exchange [] ⟨[10, 7, 4], none⟩ false,
    .forward ⟨[10, 11, 0, 15, 8], none⟩,
    .forward ⟨[1, 3, 2, 6, 14], some 16⟩,
    .forward ⟨[2, 6, 4, 13, 9], some 14⟩,
    .forward ⟨[4, 12, 9, 7, 0], some 10⟩,
    .forward ⟨[9, 4, 9, 15, 1], some 0⟩,
    .forward ⟨[18, 9, 9, 10, 3], some 0⟩,
    .forward ⟨[9, 9, 0, 1, 4, 3], none⟩]⟩,
  ⟨[5], [6], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ true,
    .forward ⟨[11, 7], none⟩,
    .forward ⟨[2, 9], some 14⟩,
    .forward ⟨[5, 9], some 8⟩]⟩,
  ⟨[5], [7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ true,
    .forward ⟨[11], some 16⟩,
    .forward ⟨[2, 9], none⟩]⟩,
  ⟨[5], [8], ⟨[11, 0, 15, 8], none⟩, [
    .exchange [11, 0, 15] ⟨[], none⟩ true,
    .forward ⟨[2, 2, 6, 11], some 10⟩,
    .forward ⟨[4, 4, 13, 3], some 2⟩,
    .forward ⟨[8, 9, 6, 7], some 4⟩]⟩,
  ⟨[5], [9], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ true,
    .forward ⟨[10, 7], some 0⟩,
    .forward ⟨[1, 8, 7], none⟩]⟩,
  ⟨[5], [10], ⟨[10, 6, 14], some 14⟩, [
    .exchange [] ⟨[6, 14], some 14⟩ true,
    .forward ⟨[10, 13, 9], some 10⟩,
    .forward ⟨[1, 5, 4, 1], none⟩]⟩,
  ⟨[5], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[8, 11], some 8⟩,
    .forward ⟨[17, 2], some 18⟩,
    .forward ⟨[8, 10, 11], none⟩,
    .forward ⟨[17, 1, 4], none⟩,
    .forward ⟨[8, 9, 5], some 8⟩]⟩,
  ⟨[5], [12], ⟨[5, 10, 7, 4], none⟩, [
    .exchange [] ⟨[10, 7, 4], none⟩ false,
    .forward ⟨[3, 4, 8, 11], some 8⟩,
    .forward ⟨[6, 8, 17, 2], some 18⟩,
    .forward ⟨[12, 17, 14, 6], some 16⟩,
    .forward ⟨[3, 11, 13, 11, 13], none⟩,
    .forward ⟨[7, 3, 8, 4, 8], none⟩]⟩,
  ⟨[5], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[5], [14], ⟨[5, 10, 7, 4], none⟩, [
    .exchange [] ⟨[10, 7, 4], none⟩ false,
    .forward ⟨[5, 6, 8, 11], some 8⟩,
    .forward ⟨[10, 12, 17, 2], some 18⟩,
    .forward ⟨[1, 4, 11, 10, 11], none⟩,
    .forward ⟨[2, 9, 3, 2, 4], none⟩]⟩,
  ⟨[5], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[11], some 12⟩,
    .forward ⟨[2, 5], none⟩]⟩,
  ⟨[5], [16], ⟨[9, 16, 7], none⟩, [
    .exchange [9] ⟨[7], none⟩ true]⟩,
  ⟨[5], [17], ⟨[5, 10, 7, 4], none⟩, [
    .exchange [] ⟨[10, 7, 4], none⟩ false,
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
  ⟨[5], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true]⟩]

theorem verified5 : witnesses5.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
