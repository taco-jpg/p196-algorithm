import HybridProfileRankData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_hybrid_rank_chunk64 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+64,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk64
theorem full_hybrid_rank_chunk68 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+68,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk68
theorem full_hybrid_rank_chunk72 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+72,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk72
theorem full_hybrid_rank_chunk76 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+76,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk76
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
