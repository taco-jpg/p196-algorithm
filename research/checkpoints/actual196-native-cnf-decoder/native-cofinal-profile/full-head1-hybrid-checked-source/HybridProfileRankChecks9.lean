import HybridProfileRankData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_hybrid_rank_chunk128 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+128,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk128
theorem full_hybrid_rank_chunk132 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+132,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk132
theorem full_hybrid_rank_chunk136 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+136,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk136
theorem full_hybrid_rank_chunk140 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+140,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel
#print axioms full_hybrid_rank_chunk140
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
