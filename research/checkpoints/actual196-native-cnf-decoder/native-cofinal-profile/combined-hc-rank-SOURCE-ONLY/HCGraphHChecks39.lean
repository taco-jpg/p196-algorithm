import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1824 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1824,by change a.val+1824<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1824
theorem hcGraphH_check_chunk1840 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1840,by change a.val+1840<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1840
theorem hcGraphH_check_chunk1856 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1856,by change a.val+1856<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1856
theorem hcGraphH_range1824 (i : Fin HCGraphHCount) (hlo : 1824≤i.val) (hhi : i.val<1872) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1824 : i.val<1840
  · have hh : i.val-1824<16 := by omega
    have he : (⟨(i.val-1824)+1824,by change (i.val-1824)+1824<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1824+1824=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1824 ⟨i.val-1824,hh⟩)
  ·
    by_cases hh1840 : i.val<1856
    · have hh : i.val-1840<16 := by omega
      have he : (⟨(i.val-1840)+1840,by change (i.val-1840)+1840<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1840+1840=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1840 ⟨i.val-1840,hh⟩)
    ·
      have hh : i.val-1856<16 := by omega
      have he : (⟨(i.val-1856)+1856,by change (i.val-1856)+1856<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1856+1856=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1856 ⟨i.val-1856,hh⟩)
#print axioms hcGraphH_range1824
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
