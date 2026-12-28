import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradeEightEnds0 : Ready ⟨[7,16,15,14,15,14,13,6,3,8,13,11,6,8,6,5,7,11,17,18,13,10], some 12⟩ ∧ Ready ⟨[7,16,15,14,15,14,13,6,3,8,6,8,13,11,6,5,7,11,17,18,13,10], some 12⟩ ∧
    Match 8 1 9 27 ⟨[7,16,15,14,15,14,13,6,3,8,13,11,6,8,6,5,7,11,17,18,13,10], some 12⟩ ⟨[7,16,15,14,15,14,13,6,3,8,6,8,13,11,6,5,7,11,17,18,13,10], some 12⟩ := by decide +kernel

def stepsEightEnds0 : List Word := [
  ⟨[15,13,12,10,12,10,7,13,6,16,12,17,7,3,13,10,15,3,16,18,8,2], some 6⟩,
  ⟨[6,10,7,4,4,4,8,11,10,13,10,11,15,10,7,5,7,9,10,16,17,10,8], none⟩]

theorem stepsEightEnds0_check : checkForwardChain ⟨[7,16,15,14,15,14,13,6,3,8,6,8,13,11,6,5,7,11,17,18,13,10], some 12⟩ stepsEightEnds0 = true := by decide +kernel
theorem tradeEightEnds1 : Ready ⟨[6,10,7,4,4,4,8,11,10,13,10,11,15,10,7,5,7,9,10,16,17,10,8], none⟩ ∧ Ready ⟨[6,10,7,4,4,4,8,11,10,11,15,10,13,10,7,5,7,9,10,16,17,10,8], none⟩ ∧
    Match 8 1 9 27 ⟨[6,10,7,4,4,4,8,11,10,13,10,11,15,10,7,5,7,9,10,16,17,10,8], none⟩ ⟨[6,10,7,4,4,4,8,11,10,11,15,10,13,10,7,5,7,9,10,16,17,10,8], none⟩ := by decide +kernel

def stepsEightEnds1 : List Word := [
  ⟨[13,0,15,8,8,8,17,3,2,4,12,2,8,1,15,10,15,9,1,14,16,1,17], none⟩,
  ⟨[4,4,6,14,16,16,16,11,5,6,7,5,10,9,7,7,7,5,11,6,12,8,9], some 16⟩]

theorem stepsEightEnds1_check : checkForwardChain ⟨[6,10,7,4,4,4,8,11,10,11,15,10,13,10,7,5,7,9,10,16,17,10,8], none⟩ stepsEightEnds1 = true := by decide +kernel

end Fusion196.LocalCounts
