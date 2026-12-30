import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradeEightEnds4 : Ready ⟨[7,15,15,7,1,2,0,18,12,6,8,7,3,12,1,3,2,4,9,14,9,9,8,6], none⟩ ∧ Ready ⟨[7,15,15,7,1,2,0,18,12,1,3,12,6,8,7,3,2,4,9,14,9,9,8,6], none⟩ ∧
    Match 8 1 9 27 ⟨[7,15,15,7,1,2,0,18,12,6,8,7,3,12,1,3,2,4,9,14,9,9,8,6], none⟩ ⟨[7,15,15,7,1,2,0,18,12,1,3,12,6,8,7,3,2,4,9,14,9,9,8,6], none⟩ := by decide +kernel

def stepsEightEnds4 : List Word := [
  ⟨[15,11,11,15,2,4,1,17,5,3,7,4,13,16,14,6,4,9,9,8,9,9,17,12], none⟩,
  ⟨[6,8,4,8,8,6,5,9,13,8,10,11,8,11,12,11,10,13,18,17,18,9,7,11], some 6⟩]

theorem stepsEightEnds4_check : checkForwardChain ⟨[7,15,15,7,1,2,0,18,12,1,3,12,6,8,7,3,2,4,9,14,9,9,8,6], none⟩ stepsEightEnds4 = true := by decide +kernel
theorem tradeEightEnds5 : Ready ⟨[6,8,4,8,8,6,5,9,13,8,10,11,8,11,12,11,10,13,18,17,18,9,7,11], some 6⟩ ∧ Ready ⟨[6,8,4,8,8,6,5,9,13,8,10,11,12,11,8,11,10,13,18,17,18,9,7,11], some 6⟩ ∧
    Match 8 1 9 27 ⟨[6,8,4,8,8,6,5,9,13,8,10,11,8,11,12,11,10,13,18,17,18,9,7,11], some 6⟩ ⟨[6,8,4,8,8,6,5,9,13,8,10,11,12,11,8,11,10,13,18,17,18,9,7,11], some 6⟩ := by decide +kernel

def stepsEightEnds5 : List Word := [
  ⟨[12,16,8,16,16,12,11,9,6,18,1,4,6,3,18,3,2,8,18,16,17,9,16,2], some 14⟩,
  ⟨[3,10,15,15,14,10,5,1,16,15,10,5,10,9,12,12,5,10,17,16,15,8,7,9,7], none⟩]

theorem stepsEightEnds5_check : checkForwardChain ⟨[6,8,4,8,8,6,5,9,13,8,10,11,12,11,8,11,10,13,18,17,18,9,7,11], some 6⟩ stepsEightEnds5 = true := by decide +kernel

end Fusion196.LocalCounts
