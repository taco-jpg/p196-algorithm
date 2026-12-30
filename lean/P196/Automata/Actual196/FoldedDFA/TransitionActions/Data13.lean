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

def witnesses13 : List Certificate := [
  ⟨[13], [13, 13], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 7, 8], none⟩,
    .forward ⟨[4, 11, 15], some 16⟩,
    .forward ⟨[9, 3, 12], some 14⟩,
    .forward ⟨[18, 7, 5], some 10⟩,
    .forward ⟨[9, 16, 12, 6], none⟩,
    .forward ⟨[10, 6, 10, 9], some 12⟩,
    .forward ⟨[1, 7, 7, 1, 3], none⟩]⟩,
  ⟨[13], [14], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 9], none⟩,
    .forward ⟨[4, 4], some 0⟩]⟩,
  ⟨[13], [15], ⟨[15], some 16⟩, [
    .exchange [] ⟨[], some 16⟩ true,
    .forward ⟨[4, 11], none⟩,
    .forward ⟨[9, 3], none⟩]⟩,
  ⟨[13], [16], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 13], none⟩,
    .forward ⟨[4, 8], some 8⟩]⟩,
  ⟨[13], [17], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 15], none⟩,
    .forward ⟨[4, 10], some 12⟩,
    .forward ⟨[9, 1], some 6⟩]⟩,
  ⟨[13], [18], ⟨[6, 13], none⟩, [
    .exchange [6] ⟨[], none⟩ false,
    .forward ⟨[13, 17], none⟩,
    .forward ⟨[4, 12], some 16⟩,
    .forward ⟨[9, 5], some 14⟩,
    .forward ⟨[18, 11], some 8⟩,
    .forward ⟨[9, 11, 10], none⟩,
    .forward ⟨[10, 1, 3], some 2⟩,
    .forward ⟨[1, 2, 4, 5], none⟩]⟩]

theorem verified13 : witnesses13.all Certificate.valid = true := by decide +kernel

end Fusion196.TransitionActions
