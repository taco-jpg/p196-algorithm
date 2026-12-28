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

def witnesses4 : List Certificate := [
  ⟨[4], [4, 4], ⟨[4, 4, 13, 9], some 14⟩, [
    .exchange [] ⟨[4, 13, 9], some 14⟩ false,
    .forward ⟨[8, 8, 9, 7, 0], some 10⟩,
    .forward ⟨[16, 16, 18, 14, 1], some 0⟩,
    .forward ⟨[7, 14, 16, 14, 6, 1], none⟩,
    .forward ⟨[15, 9, 14, 9, 13, 2], none⟩,
    .forward ⟨[6, 6, 5, 5, 4, 6], some 4⟩]⟩,
  ⟨[4], [5], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[11, 3], some 10⟩,
    .forward ⟨[2, 5, 4], none⟩]⟩,
  ⟨[4], [6], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ true,
    .forward ⟨[9, 7], none⟩]⟩,
  ⟨[4], [7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ true,
    .forward ⟨[9], some 16⟩,
    .forward ⟨[10, 6], none⟩,
    .forward ⟨[1, 7], some 12⟩,
    .forward ⟨[2, 15], some 4⟩,
    .forward ⟨[5, 10], some 10⟩,
    .forward ⟨[11, 1], some 2⟩,
    .forward ⟨[2, 3, 3], none⟩]⟩,
  ⟨[4], [8], ⟨[8, 9, 9, 15, 4, 4], none⟩, [
    .exchange [] ⟨[9, 9, 15, 4, 4], none⟩ true,
    .forward ⟨[9, 9, 9, 10, 9, 8], none⟩,
    .forward ⟨[10, 9, 9, 0, 0, 18], some 16⟩,
    .forward ⟨[1, 0, 9, 10, 0, 9, 16], none⟩,
    .forward ⟨[2, 1, 9, 0, 2, 9, 13], none⟩,
    .forward ⟨[4, 2, 18, 0, 5, 9, 7], none⟩,
    .forward ⟨[8, 5, 16, 1, 10, 18, 14], none⟩,
    .forward ⟨[16, 11, 12, 4, 1, 18, 10], none⟩,
    .forward ⟨[7, 9, 5, 7, 5, 10, 10], some 2⟩,
    .forward ⟨[14, 18, 10, 14, 11, 1, 1], some 6⟩,
    .forward ⟨[5, 14, 10, 6, 7, 3, 2, 7], none⟩,
    .forward ⟨[11, 9, 1, 13, 14, 6, 4, 14], none⟩,
    .forward ⟨[2, 1, 11, 5, 9, 11, 10, 9], some 10⟩,
    .forward ⟨[4, 3, 2, 12, 9, 3, 2, 0], some 2⟩,
    .forward ⟨[8, 6, 5, 4, 9, 7, 4, 0], some 4⟩]⟩,
  ⟨[4], [9], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[10, 1, 7], none⟩,
    .forward ⟨[1, 2, 8], some 14⟩,
    .forward ⟨[2, 4, 17], some 8⟩,
    .forward ⟨[4, 9, 14], some 18⟩,
    .forward ⟨[9, 9, 9], some 18⟩,
    .forward ⟨[10, 9, 9, 8], none⟩,
    .forward ⟨[1, 0, 9, 18], some 16⟩,
    .forward ⟨[2, 1, 9, 17], some 14⟩,
    .forward ⟨[4, 3, 9, 15], some 10⟩,
    .forward ⟨[8, 7, 9, 11], some 2⟩,
    .forward ⟨[16, 15, 9, 2], some 6⟩,
    .forward ⟨[7, 13, 5, 12, 8], none⟩,
    .forward ⟨[15, 6, 12, 4, 17], none⟩,
    .forward ⟨[6, 12, 9, 7, 12], some 16⟩,
    .forward ⟨[13, 4, 9, 16, 5], some 14⟩,
    .forward ⟨[4, 8, 14, 6, 12, 10], none⟩,
    .forward ⟨[8, 17, 8, 14, 5, 2], none⟩,
    .forward ⟨[17, 14, 18, 8, 11, 4], none⟩,
    .forward ⟨[8, 13, 14, 17, 10, 6], some 8⟩,
    .forward ⟨[17, 7, 10, 16, 1, 13], some 16⟩,
    .forward ⟨[8, 15, 8, 8, 8, 5, 11], none⟩,
    .forward ⟨[17, 10, 17, 16, 16, 11, 3], none⟩,
    .forward ⟨[8, 9, 9, 15, 14, 9, 5], some 6⟩,
    .forward ⟨[17, 9, 9, 11, 9, 9, 11], some 12⟩,
    .forward ⟨[8, 8, 0, 2, 2, 0, 2, 5], none⟩]⟩,
  ⟨[4], [10], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[1, 3, 7], none⟩]⟩,
  ⟨[4], [11], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[2, 4, 7], none⟩]⟩,
  ⟨[4], [12], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[3, 5, 7], none⟩]⟩,
  ⟨[4], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[4], [14], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[5, 7, 7], none⟩]⟩,
  ⟨[4], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[9], some 12⟩,
    .forward ⟨[10, 2], none⟩,
    .forward ⟨[1, 3], some 4⟩]⟩,
  ⟨[4], [16], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[7, 9, 7], none⟩]⟩,
  ⟨[4], [17], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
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
  ⟨[4], [18], ⟨[4, 11], some 14⟩, [
    .exchange [] ⟨[11], some 14⟩ false,
    .forward ⟨[9, 11, 7], none⟩,
    .forward ⟨[10, 1, 9], some 14⟩,
    .forward ⟨[1, 2, 11, 4], none⟩,
    .forward ⟨[2, 5, 2, 9], none⟩]⟩]

theorem verified4 : witnesses4.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
