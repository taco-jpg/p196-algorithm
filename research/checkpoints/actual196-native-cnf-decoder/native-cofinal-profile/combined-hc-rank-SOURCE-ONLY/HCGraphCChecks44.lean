import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2064 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2064,by change a.val+2064<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2064
theorem hcGraphC_check_chunk2080 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2080,by change a.val+2080<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2080
theorem hcGraphC_check_chunk2096 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2096,by change a.val+2096<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2096
theorem hcGraphC_range2064 (i : Fin HCGraphCCount) (hlo : 2064≤i.val) (hhi : i.val<2112) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2064 : i.val<2080
  · have hh : i.val-2064<16 := by omega
    have he : (⟨(i.val-2064)+2064,by change (i.val-2064)+2064<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2064+2064=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2064 ⟨i.val-2064,hh⟩)
  ·
    by_cases hh2080 : i.val<2096
    · have hh : i.val-2080<16 := by omega
      have he : (⟨(i.val-2080)+2080,by change (i.val-2080)+2080<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2080+2080=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2080 ⟨i.val-2080,hh⟩)
    ·
      have hh : i.val-2096<16 := by omega
      have he : (⟨(i.val-2096)+2096,by change (i.val-2096)+2096<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2096+2096=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2096 ⟨i.val-2096,hh⟩)
#print axioms hcGraphC_range2064
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
