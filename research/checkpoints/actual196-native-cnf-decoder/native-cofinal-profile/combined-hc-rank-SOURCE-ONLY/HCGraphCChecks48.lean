import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2256 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2256,by change a.val+2256<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2256
theorem hcGraphC_check_chunk2272 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2272,by change a.val+2272<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2272
theorem hcGraphC_check_chunk2288 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2288,by change a.val+2288<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2288
theorem hcGraphC_range2256 (i : Fin HCGraphCCount) (hlo : 2256≤i.val) (hhi : i.val<2304) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2256 : i.val<2272
  · have hh : i.val-2256<16 := by omega
    have he : (⟨(i.val-2256)+2256,by change (i.val-2256)+2256<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2256+2256=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2256 ⟨i.val-2256,hh⟩)
  ·
    by_cases hh2272 : i.val<2288
    · have hh : i.val-2272<16 := by omega
      have he : (⟨(i.val-2272)+2272,by change (i.val-2272)+2272<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2272+2272=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2272 ⟨i.val-2272,hh⟩)
    ·
      have hh : i.val-2288<16 := by omega
      have he : (⟨(i.val-2288)+2288,by change (i.val-2288)+2288<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2288+2288=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2288 ⟨i.val-2288,hh⟩)
#print axioms hcGraphC_range2256
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
