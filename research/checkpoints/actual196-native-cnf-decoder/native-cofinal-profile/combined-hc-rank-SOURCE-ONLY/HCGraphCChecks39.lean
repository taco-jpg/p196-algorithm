import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1824 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1824,by change a.val+1824<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1824
theorem hcGraphC_check_chunk1840 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1840,by change a.val+1840<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1840
theorem hcGraphC_check_chunk1856 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1856,by change a.val+1856<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1856
theorem hcGraphC_range1824 (i : Fin HCGraphCCount) (hlo : 1824≤i.val) (hhi : i.val<1872) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1824 : i.val<1840
  · have hh : i.val-1824<16 := by omega
    have he : (⟨(i.val-1824)+1824,by change (i.val-1824)+1824<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1824+1824=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1824 ⟨i.val-1824,hh⟩)
  ·
    by_cases hh1840 : i.val<1856
    · have hh : i.val-1840<16 := by omega
      have he : (⟨(i.val-1840)+1840,by change (i.val-1840)+1840<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1840+1840=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1840 ⟨i.val-1840,hh⟩)
    ·
      have hh : i.val-1856<16 := by omega
      have he : (⟨(i.val-1856)+1856,by change (i.val-1856)+1856<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1856+1856=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1856 ⟨i.val-1856,hh⟩)
#print axioms hcGraphC_range1824
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
