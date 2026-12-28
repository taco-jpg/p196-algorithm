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

def witnesses7 : List Certificate := [
  ⟨[7], [7, 7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[14, 15], some 16⟩,
    .forward ⟨[5, 11, 13], none⟩,
    .forward ⟨[11, 3, 8], none⟩,
    .forward ⟨[2, 5, 11], some 16⟩,
    .forward ⟨[4, 11, 3], some 14⟩,
    .forward ⟨[9, 2, 8], some 8⟩]⟩,
  ⟨[7], [8], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[17], some 16⟩,
    .forward ⟨[8, 15], none⟩,
    .forward ⟨[17, 11], none⟩,
    .forward ⟨[8, 10], some 4⟩,
    .forward ⟨[17, 0], some 10⟩,
    .forward ⟨[8, 8, 1], none⟩]⟩,
  ⟨[7], [9], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[10, 8], none⟩,
    .forward ⟨[1, 9], some 16⟩,
    .forward ⟨[3, 9], some 12⟩,
    .forward ⟨[7, 9], some 4⟩]⟩,
  ⟨[7], [10], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[1, 10], none⟩,
    .forward ⟨[3, 1], none⟩]⟩,
  ⟨[7], [11], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[2, 11], none⟩,
    .forward ⟨[5, 3], none⟩]⟩,
  ⟨[7], [12], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[3, 12], none⟩,
    .forward ⟨[7, 5], none⟩]⟩,
  ⟨[7], [13], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[4, 13], none⟩,
    .forward ⟨[9, 7], none⟩]⟩,
  ⟨[7], [14], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[5, 14], none⟩,
    .forward ⟨[11, 9], none⟩,
    .forward ⟨[2, 2], some 0⟩]⟩,
  ⟨[7], [15], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[6, 15], none⟩,
    .forward ⟨[13, 11], none⟩,
    .forward ⟨[4, 6], some 4⟩]⟩,
  ⟨[7], [16], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[7, 16], none⟩,
    .forward ⟨[15, 13], none⟩,
    .forward ⟨[6, 10], some 8⟩,
    .forward ⟨[13, 0], some 18⟩,
    .forward ⟨[4, 4, 9], none⟩]⟩,
  ⟨[7], [17], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[8, 17], none⟩,
    .forward ⟨[17, 15], none⟩,
    .forward ⟨[8, 14], some 12⟩,
    .forward ⟨[17, 9], some 6⟩,
    .forward ⟨[8, 7, 16], none⟩,
    .forward ⟨[16, 15, 13], none⟩,
    .forward ⟨[7, 13, 10], some 8⟩,
    .forward ⟨[15, 7, 1], some 18⟩,
    .forward ⟨[6, 13, 8, 10], none⟩,
    .forward ⟨[13, 6, 18, 1], none⟩,
    .forward ⟨[4, 10, 15, 10], some 2⟩,
    .forward ⟨[9, 1, 12, 1], some 6⟩,
    .forward ⟨[18, 3, 4, 3], some 12⟩,
    .forward ⟨[9, 12, 7, 7, 6], none⟩,
    .forward ⟨[10, 2, 10, 14, 13], some 12⟩,
    .forward ⟨[1, 3, 3, 6, 9, 7], none⟩]⟩,
  ⟨[7], [18], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ false,
    .forward ⟨[9, 18], none⟩,
    .forward ⟨[10, 8], some 18⟩,
    .forward ⟨[1, 9, 17], none⟩,
    .forward ⟨[3, 9, 15], none⟩,
    .forward ⟨[7, 9, 11], none⟩,
    .forward ⟨[15, 9, 3], none⟩,
    .forward ⟨[6, 5, 13], some 6⟩,
    .forward ⟨[12, 11, 6], some 14⟩,
    .forward ⟨[3, 5, 8, 11], none⟩,
    .forward ⟨[6, 10, 17, 3], none⟩,
    .forward ⟨[13, 1, 15, 7], none⟩,
    .forward ⟨[4, 5, 7, 13], some 14⟩,
    .forward ⟨[8, 10, 15, 7], some 10⟩,
    .forward ⟨[17, 1, 11, 16], some 0⟩,
    .forward ⟨[8, 9, 3, 9, 7], none⟩]⟩]

theorem verified7 : witnesses7.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
