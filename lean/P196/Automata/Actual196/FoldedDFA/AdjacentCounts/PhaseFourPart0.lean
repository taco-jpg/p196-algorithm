import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.LocalCounts

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem tradePhaseFour0 : Ready ⟨[7,16,15,14,15,14,13,6,3,8,13,11,6,8,6,5,7,11,17,18,13,10], some 12⟩ ∧ Ready ⟨[7,16,15,14,15,14,13,11,6,8,13,6,3,8,6,5,7,11,17,18,13,10], some 12⟩ ∧
    Match 4 4 9999 20 ⟨[7,16,15,14,15,14,13,6,3,8,13,11,6,8,6,5,7,11,17,18,13,10], some 12⟩ ⟨[7,16,15,14,15,14,13,11,6,8,13,6,3,8,6,5,7,11,17,18,13,10], some 12⟩ := by decide +kernel

def stepsPhaseFour0 : List Word := [
  ⟨[15,13,12,10,12,10,8,3,13,17,6,13,6,16,12,10,15,3,16,18,8,2], some 6⟩,
  ⟨[6,10,7,4,4,4,9,11,7,12,14,10,10,13,10,4,7,9,10,16,17,10,8], none⟩]

theorem stepsPhaseFour0_check : checkForwardChain ⟨[7,16,15,14,15,14,13,11,6,8,13,6,3,8,6,5,7,11,17,18,13,10], some 12⟩ stepsPhaseFour0 = true := by decide +kernel
theorem tradePhaseFour1 : Ready ⟨[6,10,7,4,4,4,9,11,7,12,14,10,10,13,10,4,7,9,10,16,17,10,8], none⟩ ∧ Ready ⟨[6,10,7,4,7,9,10,4,4,4,9,11,7,12,14,10,10,13,10,16,17,10,8], none⟩ ∧
    Match 4 4 9999 20 ⟨[6,10,7,4,4,4,9,11,7,12,14,10,10,13,10,4,7,9,10,16,17,10,8], none⟩ ⟨[6,10,7,4,7,9,10,4,4,4,9,11,7,12,14,10,10,13,10,16,17,10,8], none⟩ := by decide +kernel

def stepsPhaseFour1 : List Word := [
  ⟨[13,0,15,8,15,9,0,9,8,9,9,2,16,5,10,2,2,8,2,14,16,1,17], none⟩,
  ⟨[4,4,6,14,14,5,10,9,17,17,18,11,9,12,6,3,4,10,10,7,12,8,9], some 16⟩,
  ⟨[8,8,13,9,9,12,1,0,16,16,18,4,0,5,13,6,9,1,1,16,4,18,9], some 12⟩]

theorem stepsPhaseFour1_check : checkForwardChain ⟨[6,10,7,4,7,9,10,4,4,4,9,11,7,12,14,10,10,13,10,16,17,10,8], none⟩ stepsPhaseFour1 = true := by decide +kernel

end Fusion196.LocalCounts
