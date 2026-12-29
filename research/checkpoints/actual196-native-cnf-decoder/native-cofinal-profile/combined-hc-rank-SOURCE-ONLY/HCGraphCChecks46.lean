import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2160 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2160,by change a.val+2160<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2160
theorem hcGraphC_check_chunk2176 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2176,by change a.val+2176<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2176
theorem hcGraphC_check_chunk2192 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2192,by change a.val+2192<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2192
theorem hcGraphC_range2160 (i : Fin HCGraphCCount) (hlo : 2160≤i.val) (hhi : i.val<2208) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2160 : i.val<2176
  · have hh : i.val-2160<16 := by omega
    have he : (⟨(i.val-2160)+2160,by change (i.val-2160)+2160<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2160+2160=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2160 ⟨i.val-2160,hh⟩)
  ·
    by_cases hh2176 : i.val<2192
    · have hh : i.val-2176<16 := by omega
      have he : (⟨(i.val-2176)+2176,by change (i.val-2176)+2176<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2176+2176=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2176 ⟨i.val-2176,hh⟩)
    ·
      have hh : i.val-2192<16 := by omega
      have he : (⟨(i.val-2192)+2192,by change (i.val-2192)+2192<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2192+2192=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2192 ⟨i.val-2192,hh⟩)
#print axioms hcGraphC_range2160
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
