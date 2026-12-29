import HybridRankDense92Center0
import HybridRankDense93Center0
import HybridRankDense93Center6
import HybridRankDense94Center0
import HybridRankDense94Center6
import HybridRankDense95Center0
import HybridRankDense95Center6
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_rank_dense_92 (z : Fin 11) : fullIndividualCheck 92 z=true ∧ FullGroupEvidence 92 z := by
  simpa only [Nat.add_zero] using (full_rank_dense_92_0 z)
#print axioms full_rank_dense_92
theorem full_rank_dense_93 (z : Fin 11) : fullIndividualCheck 93 z=true ∧ FullGroupEvidence 93 z := by
  by_cases h : z.val<6
  · have he : (⟨z.val+0,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val+0=z.val; omega)
    simpa only [he] using (full_rank_dense_93_0 ⟨z.val,h⟩)
  · have ht : z.val-6<5 := by have := z.isLt; omega
    have he : (⟨z.val-6+6,by have := z.isLt; omega⟩ : Fin 11)=z := Fin.ext (by change z.val-6+6=z.val; omega)
    simpa only [he] using (full_rank_dense_93_6 ⟨z.val-6,ht⟩)
#print axioms full_rank_dense_93
theorem full_rank_dense_94 (z : Fin 11) : fullIndividualCheck 94 z=true ∧ FullGroupEvidence 94 z := by
  by_cases h : z.val<6
  · have he : (⟨z.val+0,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val+0=z.val; omega)
    simpa only [he] using (full_rank_dense_94_0 ⟨z.val,h⟩)
  · have ht : z.val-6<5 := by have := z.isLt; omega
    have he : (⟨z.val-6+6,by have := z.isLt; omega⟩ : Fin 11)=z := Fin.ext (by change z.val-6+6=z.val; omega)
    simpa only [he] using (full_rank_dense_94_6 ⟨z.val-6,ht⟩)
#print axioms full_rank_dense_94
theorem full_rank_dense_95 (z : Fin 11) : fullIndividualCheck 95 z=true ∧ FullGroupEvidence 95 z := by
  by_cases h : z.val<6
  · have he : (⟨z.val+0,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val+0=z.val; omega)
    simpa only [he] using (full_rank_dense_95_0 ⟨z.val,h⟩)
  · have ht : z.val-6<5 := by have := z.isLt; omega
    have he : (⟨z.val-6+6,by have := z.isLt; omega⟩ : Fin 11)=z := Fin.ext (by change z.val-6+6=z.val; omega)
    simpa only [he] using (full_rank_dense_95_6 ⟨z.val-6,ht⟩)
#print axioms full_rank_dense_95
theorem full_hybrid_rank_chunk92 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+92,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by
  intro a z
  have ha : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 := by have := a.isLt; omega
  rcases ha with ha|ha
  · have he : (⟨a.val+92,by have := a.isLt; omega⟩ : Fin 223)=92 := Fin.ext (by change a.val+92=92; omega)
    simpa only [he] using full_rank_dense_92 z
  · rcases ha with ha|ha
    · have he : (⟨a.val+92,by have := a.isLt; omega⟩ : Fin 223)=93 := Fin.ext (by change a.val+92=93; omega)
      simpa only [he] using full_rank_dense_93 z
    · rcases ha with ha|ha
      · have he : (⟨a.val+92,by have := a.isLt; omega⟩ : Fin 223)=94 := Fin.ext (by change a.val+92=94; omega)
        simpa only [he] using full_rank_dense_94 z
      · have he : (⟨a.val+92,by have := a.isLt; omega⟩ : Fin 223)=95 := Fin.ext (by change a.val+92=95; omega)
        simpa only [he] using full_rank_dense_95 z
#print axioms full_hybrid_rank_chunk92

end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
