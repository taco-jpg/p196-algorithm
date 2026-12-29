import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk48 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+48,by change a.val+48<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk48
theorem hcGraphC_check_chunk64 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+64,by change a.val+64<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk64
theorem hcGraphC_check_chunk80 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+80,by change a.val+80<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk80
theorem hcGraphC_range48 (i : Fin HCGraphCCount) (hlo : 48≤i.val) (hhi : i.val<96) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh48 : i.val<64
  · have hh : i.val-48<16 := by omega
    have he : (⟨(i.val-48)+48,by change (i.val-48)+48<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-48+48=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk48 ⟨i.val-48,hh⟩)
  ·
    by_cases hh64 : i.val<80
    · have hh : i.val-64<16 := by omega
      have he : (⟨(i.val-64)+64,by change (i.val-64)+64<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-64+64=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk64 ⟨i.val-64,hh⟩)
    ·
      have hh : i.val-80<16 := by omega
      have he : (⟨(i.val-80)+80,by change (i.val-80)+80<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-80+80=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk80 ⟨i.val-80,hh⟩)
#print axioms hcGraphC_range48
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
