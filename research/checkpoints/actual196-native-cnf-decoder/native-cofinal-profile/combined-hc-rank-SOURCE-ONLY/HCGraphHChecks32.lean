import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1488 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1488,by change a.val+1488<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1488
theorem hcGraphH_check_chunk1504 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1504,by change a.val+1504<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1504
theorem hcGraphH_check_chunk1520 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1520,by change a.val+1520<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1520
theorem hcGraphH_range1488 (i : Fin HCGraphHCount) (hlo : 1488≤i.val) (hhi : i.val<1536) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1488 : i.val<1504
  · have hh : i.val-1488<16 := by omega
    have he : (⟨(i.val-1488)+1488,by change (i.val-1488)+1488<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1488+1488=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1488 ⟨i.val-1488,hh⟩)
  ·
    by_cases hh1504 : i.val<1520
    · have hh : i.val-1504<16 := by omega
      have he : (⟨(i.val-1504)+1504,by change (i.val-1504)+1504<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1504+1504=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1504 ⟨i.val-1504,hh⟩)
    ·
      have hh : i.val-1520<16 := by omega
      have he : (⟨(i.val-1520)+1520,by change (i.val-1520)+1520<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1520+1520=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1520 ⟨i.val-1520,hh⟩)
#print axioms hcGraphH_range1488
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
