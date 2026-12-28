import P196.Automata.Actual196.FoldedDFA.TransitionActions.Core

/-! Generated witness data for the tested powers of letter actions. -/
namespace Fusion196.PowerRefinement
open Fusion196.TransitionActions Fusion196.LocalCounts
open Agent104.DFASafety Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tableChunk07_1 : List Certificate := [
  ⟨[7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], ⟨[18, 7], some 0⟩, [
    .exchange [18] ⟨[], some 0⟩ false,
    .forward ⟨[9, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 7], none⟩,
    .forward ⟨[10, 6, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12], some 14⟩,
    .forward ⟨[1, 7, 9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8], none⟩]⟩]

theorem verifiedChunk07_1 : (tableChunk07_1.all Certificate.valid) = true := by decide +kernel

end Fusion196.PowerRefinement
