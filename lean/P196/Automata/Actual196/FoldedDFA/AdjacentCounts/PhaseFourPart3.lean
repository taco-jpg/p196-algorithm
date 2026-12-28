import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradePhaseFour6 : Ready ⟨[14,2,17,1,4,13,9,7,0,8,12,4,0,12,13,1,1,4,12,4,1,5,12,7,6], none⟩ ∧ Ready ⟨[14,2,17,1,1,4,12,4,0,12,13,1,4,13,9,7,0,8,12,4,1,5,12,7,6], none⟩ ∧
    Match 4 4 9999 20 ⟨[14,2,17,1,4,13,9,7,0,8,12,4,0,12,13,1,1,4,12,4,1,5,12,7,6], none⟩ ⟨[14,2,17,1,1,4,12,4,0,12,13,1,4,13,9,7,0,8,12,4,1,5,12,7,6], none⟩ := by decide +kernel

def stepsPhaseFour6 : List Word := [
  ⟨[5,7,10,9,2,5,7,7,4,3,7,5,5,8,3,17,7,8,11,7,5,6,8,10,13], some 12⟩,
  ⟨[10,15,0,9,5,10,14,14,8,6,14,10,10,16,7,14,15,17,2,15,10,12,17,1,8], some 6⟩]

theorem stepsPhaseFour6_check : checkForwardChain ⟨[14,2,17,1,1,4,12,4,0,12,13,1,4,13,9,7,0,8,12,4,1,5,12,7,6], none⟩ stepsPhaseFour6 = true := by decide +kernel
theorem tradePhaseFour7 : Ready ⟨[10,15,0,9,5,10,14,14,8,6,14,10,10,16,7,14,15,17,2,15,10,12,17,1,8], some 6⟩ ∧ Ready ⟨[10,15,0,9,5,10,14,10,10,16,7,14,8,6,14,14,15,17,2,15,10,12,17,1,8], some 6⟩ ∧
    Match 4 4 9999 20 ⟨[10,15,0,9,5,10,14,14,8,6,14,10,10,16,7,14,15,17,2,15,10,12,17,1,8], some 6⟩ ⟨[10,15,0,9,5,10,14,10,10,16,7,14,8,6,14,14,15,17,2,15,10,12,17,1,8], some 6⟩ := by decide +kernel

def stepsPhaseFour7 : List Word := [
  ⟨[1,7,6,9,14,6,6,6,2,8,14,12,13,14,11,10,11,14,10,8,7,4,11,9,9,14], none⟩]

theorem stepsPhaseFour7_check : checkForwardChain ⟨[10,15,0,9,5,10,14,10,10,16,7,14,8,6,14,14,15,17,2,15,10,12,17,1,8], some 6⟩ stepsPhaseFour7 = true := by decide +kernel

end Fusion196.LocalCounts
