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

def witnesses10 : List Certificate := [
  ⟨[10], [10, 10], ⟨[6, 10, 4, 4, 6], some 4⟩, [
    .exchange [6] ⟨[4, 4, 6], some 4⟩ false,
    .forward ⟨[13, 1, 1, 9, 8, 12], some 8⟩,
    .forward ⟨[4, 5, 2, 10, 17, 11, 11], none⟩,
    .forward ⟨[8, 10, 5, 1, 16, 4, 4], none⟩,
    .forward ⟨[17, 0, 11, 3, 12, 9, 8], none⟩,
    .forward ⟨[8, 8, 2, 5, 6, 2, 18], some 16⟩,
    .forward ⟨[16, 16, 4, 10, 12, 5, 17], some 14⟩,
    .forward ⟨[7, 14, 11, 5, 4, 8, 13, 13], none⟩,
    .forward ⟨[15, 9, 3, 11, 8, 17, 7, 8], none⟩,
    .forward ⟨[6, 5, 13, 5, 10, 16, 15, 15], some 16⟩,
    .forward ⟨[12, 11, 6, 12, 1, 14, 12, 12], some 14⟩,
    .forward ⟨[3, 5, 8, 9, 4, 6, 8, 6, 8], none⟩]⟩,
  ⟨[10], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[9, 1], some 10⟩,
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
  ⟨[10], [12], ⟨[10, 6, 14], some 14⟩, [
    .exchange [] ⟨[6, 14], some 14⟩ false,
    .forward ⟨[3, 9, 11, 10], none⟩,
    .forward ⟨[7, 9, 3, 2], none⟩]⟩,
  ⟨[10], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true,
    .forward ⟨[13, 1], none⟩,
    .forward ⟨[4, 5], some 2⟩]⟩,
  ⟨[10], [14], ⟨[10, 6, 14], some 14⟩, [
    .exchange [] ⟨[6, 14], some 14⟩ false,
    .forward ⟨[5, 11, 11, 10], none⟩,
    .forward ⟨[11, 3, 4, 2], none⟩,
    .forward ⟨[2, 5, 7, 6], some 4⟩]⟩,
  ⟨[10], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[1, 8], none⟩]⟩,
  ⟨[10], [16], ⟨[16, 18, 14, 1], some 0⟩, [
    .exchange [] ⟨[18, 14, 1], some 0⟩ true,
    .forward ⟨[1, 10, 14, 6, 1], none⟩,
    .forward ⟨[3, 1, 9, 13, 2], none⟩,
    .forward ⟨[6, 3, 9, 6, 5], none⟩]⟩,
  ⟨[10], [17], ⟨[1, 7, 11, 10], none⟩, [
    .exchange [1, 7, 11] ⟨[], none⟩ false,
    .forward ⟨[2, 15, 3, 16], none⟩,
    .forward ⟨[5, 10, 8, 13], none⟩,
    .forward ⟨[11, 0, 18, 7], none⟩,
    .forward ⟨[2, 2, 9, 16], some 14⟩,
    .forward ⟨[4, 5, 9, 13], some 10⟩,
    .forward ⟨[8, 11, 9, 7], some 2⟩,
    .forward ⟨[17, 2, 9, 15], some 4⟩,
    .forward ⟨[8, 10, 12, 5, 10], none⟩,
    .forward ⟨[17, 1, 5, 12, 1], none⟩,
    .forward ⟨[8, 9, 6, 8, 4], some 2⟩]⟩,
  ⟨[10], [18], ⟨[18, 7], some 0⟩, [
    .exchange [] ⟨[7], some 0⟩ true,
    .forward ⟨[1, 8, 7], none⟩]⟩]

theorem verified10 : witnesses10.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
