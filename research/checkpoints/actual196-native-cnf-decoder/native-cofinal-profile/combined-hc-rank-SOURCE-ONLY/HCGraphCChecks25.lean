import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1152 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1152,by change a.val+1152<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1152
theorem hcGraphC_check_chunk1168 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1168,by change a.val+1168<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1168
theorem hcGraphC_check_chunk1184 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1184,by change a.val+1184<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1184
theorem hcGraphC_range1152 (i : Fin HCGraphCCount) (hlo : 1152≤i.val) (hhi : i.val<1200) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1152 : i.val<1168
  · have hh : i.val-1152<16 := by omega
    have he : (⟨(i.val-1152)+1152,by change (i.val-1152)+1152<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1152+1152=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1152 ⟨i.val-1152,hh⟩)
  ·
    by_cases hh1168 : i.val<1184
    · have hh : i.val-1168<16 := by omega
      have he : (⟨(i.val-1168)+1168,by change (i.val-1168)+1168<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1168+1168=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1168 ⟨i.val-1168,hh⟩)
    ·
      have hh : i.val-1184<16 := by omega
      have he : (⟨(i.val-1184)+1184,by change (i.val-1184)+1184<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1184+1184=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1184 ⟨i.val-1184,hh⟩)
#print axioms hcGraphC_range1152
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
