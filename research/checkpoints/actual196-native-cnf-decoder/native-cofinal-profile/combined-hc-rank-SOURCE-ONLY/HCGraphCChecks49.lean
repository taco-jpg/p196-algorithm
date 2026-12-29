import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2304 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2304,by change a.val+2304<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2304
theorem hcGraphC_check_chunk2320 : ∀ (a : Fin 11), let i : Fin HCGraphCCount := ⟨a.val+2320,by change a.val+2320<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2320
theorem hcGraphC_range2304 (i : Fin HCGraphCCount) (hlo : 2304≤i.val) (hhi : i.val<2331) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2304 : i.val<2320
  · have hh : i.val-2304<16 := by omega
    have he : (⟨(i.val-2304)+2304,by change (i.val-2304)+2304<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2304+2304=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2304 ⟨i.val-2304,hh⟩)
  ·
    have hh : i.val-2320<11 := by omega
    have he : (⟨(i.val-2320)+2320,by change (i.val-2320)+2320<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2320+2320=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2320 ⟨i.val-2320,hh⟩)
#print axioms hcGraphC_range2304
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
