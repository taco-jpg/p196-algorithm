import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradeEightEnds2 : Ready ⟨[4,4,6,14,16,16,16,11,5,6,7,5,10,9,7,7,7,5,11,6,12,8,9], some 16⟩ ∧ Ready ⟨[4,4,6,14,16,16,16,11,5,10,9,7,7,5,6,7,7,5,11,6,12,8,9], some 16⟩ ∧
    Match 8 1 9 27 ⟨[4,4,6,14,16,16,16,11,5,6,7,5,10,9,7,7,7,5,11,6,12,8,9], some 16⟩ ⟨[4,4,6,14,16,16,16,11,5,10,9,7,7,5,6,7,7,5,11,6,12,8,9], some 16⟩ := by decide +kernel

def stepsEightEnds2 : List Word := [
  ⟨[8,8,13,9,14,14,14,3,12,0,9,15,14,10,12,14,14,11,2,14,4,18,9], some 12⟩,
  ⟨[16,17,7,0,10,10,9,8,4,2,9,11,10,2,6,10,10,3,6,8,10,17,0], some 6⟩]

theorem stepsEightEnds2_check : checkForwardChain ⟨[4,4,6,14,16,16,16,11,5,10,9,7,7,5,6,7,7,5,11,6,12,8,9], some 16⟩ stepsEightEnds2 = true := by decide +kernel
theorem tradeEightEnds3 : Ready ⟨[16,17,7,0,10,10,9,8,4,2,9,11,10,2,6,10,10,3,6,8,10,17,0], some 6⟩ ∧ Ready ⟨[16,17,7,0,10,10,9,8,4,2,6,10,2,9,11,10,10,3,6,8,10,17,0], some 6⟩ ∧
    Match 8 1 9 27 ⟨[16,17,7,0,10,10,9,8,4,2,9,11,10,2,6,10,10,3,6,8,10,17,0], some 6⟩ ⟨[16,17,7,0,10,10,9,8,4,2,6,10,2,9,11,10,10,3,6,8,10,17,0], some 6⟩ := by decide +kernel

def stepsEightEnds3 : List Word := [
  ⟨[7,15,15,7,1,2,0,18,12,6,8,7,3,12,1,3,2,4,9,14,9,9,8,6], none⟩]

theorem stepsEightEnds3_check : checkForwardChain ⟨[16,17,7,0,10,10,9,8,4,2,6,10,2,9,11,10,10,3,6,8,10,17,0], some 6⟩ stepsEightEnds3 = true := by decide +kernel

end Fusion196.LocalCounts
