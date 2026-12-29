import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1392 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1392,by change a.val+1392<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1392
theorem hcGraphH_check_chunk1408 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1408,by change a.val+1408<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1408
theorem hcGraphH_check_chunk1424 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1424,by change a.val+1424<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1424
theorem hcGraphH_range1392 (i : Fin HCGraphHCount) (hlo : 1392≤i.val) (hhi : i.val<1440) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1392 : i.val<1408
  · have hh : i.val-1392<16 := by omega
    have he : (⟨(i.val-1392)+1392,by change (i.val-1392)+1392<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1392+1392=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1392 ⟨i.val-1392,hh⟩)
  ·
    by_cases hh1408 : i.val<1424
    · have hh : i.val-1408<16 := by omega
      have he : (⟨(i.val-1408)+1408,by change (i.val-1408)+1408<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1408+1408=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1408 ⟨i.val-1408,hh⟩)
    ·
      have hh : i.val-1424<16 := by omega
      have he : (⟨(i.val-1424)+1424,by change (i.val-1424)+1424<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1424+1424=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1424 ⟨i.val-1424,hh⟩)
#print axioms hcGraphH_range1392
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
