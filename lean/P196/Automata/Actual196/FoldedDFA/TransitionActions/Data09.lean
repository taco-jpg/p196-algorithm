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

def witnesses9 : List Certificate := [
  ⟨[9], [9, 9], ⟨[9, 16, 7], none⟩, [
    .exchange [] ⟨[16, 7], none⟩ false,
    .forward ⟨[10, 9, 6, 14], some 14⟩,
    .forward ⟨[1, 0, 16, 11, 10], none⟩,
    .forward ⟨[2, 1, 13, 4, 2], none⟩,
    .forward ⟨[4, 3, 6, 9, 4], none⟩]⟩,
  ⟨[9], [10], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ false,
    .forward ⟨[1, 4, 4], none⟩]⟩,
  ⟨[9], [11], ⟨[4, 11], some 14⟩, [
    .exchange [4] ⟨[], some 14⟩ true,
    .forward ⟨[9, 9], some 8⟩]⟩,
  ⟨[9], [12], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ false,
    .forward ⟨[3, 6, 4], none⟩]⟩,
  ⟨[9], [13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ true]⟩,
  ⟨[9], [14], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ false,
    .forward ⟨[5, 8, 4], none⟩]⟩,
  ⟨[9], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[10, 6], none⟩,
    .forward ⟨[1, 7], some 12⟩,
    .forward ⟨[2, 15], some 4⟩,
    .forward ⟨[5, 10], some 10⟩,
    .forward ⟨[11, 1], some 2⟩,
    .forward ⟨[2, 3, 3], none⟩]⟩,
  ⟨[9], [16], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ false,
    .forward ⟨[7, 10, 4], none⟩,
    .forward ⟨[15, 0, 9], none⟩,
    .forward ⟨[6, 6, 9], some 18⟩,
    .forward ⟨[12, 13, 9], some 16⟩,
    .forward ⟨[3, 7, 4, 7], none⟩]⟩,
  ⟨[9], [17], ⟨[4, 4, 13, 9], some 14⟩, [
    .exchange [4, 4, 13] ⟨[], some 14⟩ false,
    .forward ⟨[8, 9, 7, 16], some 10⟩,
    .forward ⟨[16, 18, 15, 13], some 2⟩,
    .forward ⟨[7, 16, 15, 10, 6], none⟩,
    .forward ⟨[15, 13, 12, 1, 13], none⟩,
    .forward ⟨[6, 10, 7, 4, 5], some 8⟩,
    .forward ⟨[13, 0, 15, 8, 10], some 16⟩,
    .forward ⟨[4, 4, 6, 14, 9, 8], none⟩,
    .forward ⟨[8, 8, 13, 8, 9, 17], none⟩,
    .forward ⟨[16, 17, 6, 18, 9, 15], none⟩,
    .forward ⟨[7, 15, 14, 15, 9, 6], some 12⟩,
    .forward ⟨[15, 11, 10, 11, 9, 14], some 4⟩,
    .forward ⟨[6, 8, 3, 3, 2, 5, 9], none⟩]⟩,
  ⟨[9], [18], ⟨[9, 3], some 10⟩, [
    .exchange [] ⟨[3], some 10⟩ false,
    .forward ⟨[9, 12, 4], none⟩,
    .forward ⟨[10, 2, 7], some 8⟩,
    .forward ⟨[1, 3, 9, 15], none⟩,
    .forward ⟨[2, 7, 9, 11], none⟩,
    .forward ⟨[4, 15, 9, 3], none⟩,
    .forward ⟨[9, 10, 9, 7], none⟩,
    .forward ⟨[10, 0, 0, 17], some 14⟩,
    .forward ⟨[1, 1, 0, 8, 13], none⟩,
    .forward ⟨[2, 2, 0, 17, 7], none⟩,
    .forward ⟨[4, 4, 1, 14, 15], none⟩,
    .forward ⟨[8, 8, 3, 9, 12], none⟩,
    .forward ⟨[16, 16, 7, 9, 5], none⟩,
    .forward ⟨[7, 14, 14, 16, 14], some 10⟩,
    .forward ⟨[15, 9, 10, 14, 10], some 2⟩,
    .forward ⟨[6, 6, 1, 6, 6, 3], none⟩]⟩]

theorem verified9 : witnesses9.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
