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

def witnesses6 : List Certificate := [
  ⟨[6], [6, 6], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[12, 13, 7], none⟩,
    .forward ⟨[3, 7, 11], some 14⟩,
    .forward ⟨[6, 15, 3], some 10⟩,
    .forward ⟨[13, 10, 8], some 0⟩,
    .forward ⟨[4, 5, 9, 8], none⟩]⟩,
  ⟨[6], [7], ⟨[7], some 18⟩, [
    .exchange [] ⟨[], some 18⟩ true,
    .forward ⟨[13], some 16⟩,
    .forward ⟨[4, 11], none⟩,
    .forward ⟨[9, 3], none⟩]⟩,
  ⟨[6], [8], ⟨[10, 6, 14], some 14⟩, [
    .exchange [10] ⟨[14], some 14⟩ false,
    .forward ⟨[1, 9, 13, 10], none⟩,
    .forward ⟨[3, 9, 7, 2], none⟩]⟩,
  ⟨[6], [9], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[10, 3], some 8⟩,
    .forward ⟨[1, 4, 11], none⟩,
    .forward ⟨[2, 9, 3], none⟩]⟩,
  ⟨[6], [10], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[1, 5], some 8⟩]⟩,
  ⟨[6], [11], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[2, 6], some 8⟩]⟩,
  ⟨[6], [12], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[3, 7], some 8⟩]⟩,
  ⟨[6], [13], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[4, 8], some 8⟩]⟩,
  ⟨[6], [14], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[5, 9], some 8⟩]⟩,
  ⟨[6], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[13], some 12⟩,
    .forward ⟨[4, 7], none⟩]⟩,
  ⟨[6], [16], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[7, 11], some 8⟩,
    .forward ⟨[15, 2], some 18⟩,
    .forward ⟨[6, 8, 11], none⟩,
    .forward ⟨[12, 17, 3], none⟩,
    .forward ⟨[3, 11, 11], some 6⟩,
    .forward ⟨[7, 3, 3], some 14⟩,
    .forward ⟨[14, 6, 7], some 8⟩,
    .forward ⟨[5, 11, 13, 15], none⟩,
    .forward ⟨[11, 3, 8, 12], none⟩,
    .forward ⟨[2, 5, 11, 11], some 6⟩,
    .forward ⟨[4, 11, 3, 3], some 14⟩,
    .forward ⟨[9, 2, 7, 7], some 8⟩]⟩,
  ⟨[6], [17], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[8, 12], some 8⟩,
    .forward ⟨[17, 4], some 18⟩,
    .forward ⟨[8, 12, 13], none⟩,
    .forward ⟨[17, 5, 8], none⟩,
    .forward ⟨[8, 13, 13], some 16⟩,
    .forward ⟨[17, 7, 8], some 14⟩,
    .forward ⟨[8, 15, 15, 13], none⟩,
    .forward ⟨[17, 11, 12, 8], none⟩,
    .forward ⟨[8, 10, 5, 11], some 16⟩,
    .forward ⟨[17, 0, 12, 3], some 14⟩,
    .forward ⟨[8, 8, 3, 6, 8], none⟩]⟩,
  ⟨[6], [18], ⟨[6, 13], none⟩, [
    .exchange [] ⟨[13], none⟩ false,
    .forward ⟨[9, 13], some 8⟩,
    .forward ⟨[10, 3, 12], none⟩,
    .forward ⟨[1, 4, 6], some 6⟩]⟩]

theorem verified6 : witnesses6.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
