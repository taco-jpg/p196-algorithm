import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1488 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1488,by change a.val+1488<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1488
theorem hcGraphC_check_chunk1504 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1504,by change a.val+1504<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1504
theorem hcGraphC_check_chunk1520 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1520,by change a.val+1520<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1520
theorem hcGraphC_range1488 (i : Fin HCGraphCCount) (hlo : 1488≤i.val) (hhi : i.val<1536) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1488 : i.val<1504
  · have hh : i.val-1488<16 := by omega
    have he : (⟨(i.val-1488)+1488,by change (i.val-1488)+1488<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1488+1488=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1488 ⟨i.val-1488,hh⟩)
  ·
    by_cases hh1504 : i.val<1520
    · have hh : i.val-1504<16 := by omega
      have he : (⟨(i.val-1504)+1504,by change (i.val-1504)+1504<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1504+1504=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1504 ⟨i.val-1504,hh⟩)
    ·
      have hh : i.val-1520<16 := by omega
      have he : (⟨(i.val-1520)+1520,by change (i.val-1520)+1520<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1520+1520=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1520 ⟨i.val-1520,hh⟩)
#print axioms hcGraphC_range1488
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
