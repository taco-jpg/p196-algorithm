import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradePhaseFour2 : Ready ⟨[8,8,13,9,9,12,1,0,16,16,18,4,0,5,13,6,9,1,1,16,4,18,9], some 12⟩ ∧ Ready ⟨[8,8,13,9,9,1,1,0,16,16,18,4,0,5,13,6,9,12,1,16,4,18,9], some 12⟩ ∧
    Match 4 4 9999 20 ⟨[8,8,13,9,9,12,1,0,16,16,18,4,0,5,13,6,9,1,1,16,4,18,9], some 12⟩ ⟨[8,8,13,9,9,1,1,0,16,16,18,4,0,5,13,6,9,12,1,16,4,18,9], some 12⟩ := by decide +kernel

def stepsPhaseFour2 : List Word := [
  ⟨[16,17,6,9,9,3,2,1,13,14,17,9,0,11,6,14,9,4,4,12,10,17,0], some 6⟩]

theorem stepsPhaseFour2_check : checkForwardChain ⟨[8,8,13,9,9,1,1,0,16,16,18,4,0,5,13,6,9,12,1,16,4,18,9], some 12⟩ stepsPhaseFour2 = true := by decide +kernel
theorem tradePhaseFour3 : Ready ⟨[16,17,6,9,9,3,2,1,13,14,17,9,0,11,6,14,9,4,4,12,10,17,0], some 6⟩ ∧ Ready ⟨[16,17,6,9,0,11,6,14,9,3,2,1,13,14,17,9,9,4,4,12,10,17,0], some 6⟩ ∧
    Match 4 4 9999 20 ⟨[16,17,6,9,9,3,2,1,13,14,17,9,0,11,6,14,9,4,4,12,10,17,0], some 6⟩ ⟨[16,17,6,9,0,11,6,14,9,3,2,1,13,14,17,9,9,4,4,12,10,17,0], some 6⟩ := by decide +kernel

def stepsPhaseFour3 : List Word := [
  ⟨[7,15,14,15,9,2,8,11,4,13,5,3,5,9,13,7,9,14,8,7,4,9,8,6], none⟩]

theorem stepsPhaseFour3_check : checkForwardChain ⟨[16,17,6,9,0,11,6,14,9,3,2,1,13,14,17,9,9,4,4,12,10,17,0], some 6⟩ stepsPhaseFour3 = true := by decide +kernel

end Fusion196.LocalCounts
