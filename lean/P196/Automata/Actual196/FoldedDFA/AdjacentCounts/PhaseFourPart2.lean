import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradePhaseFour4 : Ready ⟨[7,15,14,15,9,2,8,11,4,13,5,3,5,9,13,7,9,14,8,7,4,9,8,6], none⟩ ∧ Ready ⟨[7,15,14,15,9,14,8,11,4,13,5,3,5,9,13,7,9,2,8,7,4,9,8,6], none⟩ ∧
    Match 4 4 9999 20 ⟨[7,15,14,15,9,2,8,11,4,13,5,3,5,9,13,7,9,14,8,7,4,9,8,6], none⟩ ⟨[7,15,14,15,9,14,8,11,4,13,5,3,5,9,13,7,9,2,8,7,4,9,8,6], none⟩ := by decide +kernel

def stepsPhaseFour4 : List Word := [
  ⟨[15,11,10,12,0,9,18,2,10,6,11,6,11,9,6,15,18,4,16,14,8,18,16,12], none⟩,
  ⟨[6,8,3,4,3,10,8,11,3,7,8,8,8,1,16,12,15,13,11,12,13,17,16,10], some 6⟩,
  ⟨[12,16,6,8,7,0,18,2,7,14,16,16,16,3,13,6,12,8,4,6,8,16,14,1], some 14⟩,
  ⟨[3,10,13,14,15,7,9,11,9,12,12,14,14,10,7,10,9,11,12,10,14,15,12,6,6], none⟩]

theorem stepsPhaseFour4_check : checkForwardChain ⟨[7,15,14,15,9,14,8,11,4,13,5,3,5,9,13,7,9,2,8,7,4,9,8,6], none⟩ stepsPhaseFour4 = true := by decide +kernel
theorem tradePhaseFour5 : Ready ⟨[3,10,13,14,15,7,9,11,9,12,12,14,14,10,7,10,9,11,12,10,14,15,12,6,6], none⟩ ∧ Ready ⟨[3,10,13,14,15,7,9,11,9,11,12,10,9,12,12,14,14,10,7,10,14,15,12,6,6], none⟩ ∧
    Match 4 4 9999 20 ⟨[3,10,13,14,15,7,9,11,9,12,12,14,14,10,7,10,9,11,12,10,14,15,12,6,6], none⟩ ⟨[3,10,13,14,15,7,9,11,9,11,12,10,9,12,12,14,14,10,7,10,14,15,12,6,6], none⟩ := by decide +kernel

def stepsPhaseFour5 : List Word := [
  ⟨[7,1,8,10,11,16,9,3,0,4,6,2,0,6,6,10,10,1,16,1,10,12,5,13,12], none⟩,
  ⟨[14,2,17,1,4,13,9,7,0,8,12,4,0,12,13,1,1,4,12,4,1,5,12,7,6], none⟩]

theorem stepsPhaseFour5_check : checkForwardChain ⟨[3,10,13,14,15,7,9,11,9,11,12,10,9,12,12,14,14,10,7,10,14,15,12,6,6], none⟩ stepsPhaseFour5 = true := by decide +kernel

end Fusion196.LocalCounts
