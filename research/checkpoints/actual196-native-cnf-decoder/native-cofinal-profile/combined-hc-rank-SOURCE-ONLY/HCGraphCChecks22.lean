import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1008 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1008,by change a.val+1008<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1008
theorem hcGraphC_check_chunk1024 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1024,by change a.val+1024<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1024
theorem hcGraphC_check_chunk1040 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1040,by change a.val+1040<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1040
theorem hcGraphC_range1008 (i : Fin HCGraphCCount) (hlo : 1008≤i.val) (hhi : i.val<1056) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1008 : i.val<1024
  · have hh : i.val-1008<16 := by omega
    have he : (⟨(i.val-1008)+1008,by change (i.val-1008)+1008<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1008+1008=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1008 ⟨i.val-1008,hh⟩)
  ·
    by_cases hh1024 : i.val<1040
    · have hh : i.val-1024<16 := by omega
      have he : (⟨(i.val-1024)+1024,by change (i.val-1024)+1024<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1024+1024=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1024 ⟨i.val-1024,hh⟩)
    ·
      have hh : i.val-1040<16 := by omega
      have he : (⟨(i.val-1040)+1040,by change (i.val-1040)+1040<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1040+1040=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1040 ⟨i.val-1040,hh⟩)
#print axioms hcGraphC_range1008
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
