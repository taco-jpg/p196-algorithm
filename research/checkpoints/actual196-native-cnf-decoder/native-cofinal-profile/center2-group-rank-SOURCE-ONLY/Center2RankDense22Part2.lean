import Center2GroupRankData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_group_rank_chunk22_center3 : ∀ (z : Fin 3), let j : Fin 11 := ⟨z.val+3,by have := z.isLt; omega⟩; center2GroupCheck 22 j := by decide +kernel
#print axioms center2_group_rank_chunk22_center3
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
